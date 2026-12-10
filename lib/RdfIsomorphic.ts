import * as RDF from "@rdfjs/types";
import {quadToStringQuad, stringQuadToQuad, termToString} from "rdf-string";
import {everyTerms, getBlankNodes, getTerms, someTerms, uniqTerms, getTermsNested} from "rdf-terms";

// tslint:disable-next-line:no-var-requires
const MurmurHash3 = require('imurmurhash');

/**
 * Determines if the two given graphs are isomorphic.
 *
 * @param {Quad[]} graphA An array of quads, order is not important.
 * @param {Quad[]} graphB An array of quads, order is not important.
 * @return {boolean} If the two given graphs are isomorphic.
 */
export function isomorphic<Q extends RDF.BaseQuad = RDF.Quad>(graphA: Q[], graphB: Q[]): boolean {
  return !!getBijection(graphA, graphB);
}

/**
 * Calculate a hash of graphA blank nodes to graphB blank nodes.
 * This represents a bijection from graphA's blank nodes to graphB's blank nodes.
 *
 * @param {Quad[]} graphA An array of quads, order is not important.
 * @param {Quad[]} graphB An array of quads, order is not important.
 * @return {IBijection} A hash representing a bijection, or null if none could be found.
 */
export function getBijection<Q extends RDF.BaseQuad = RDF.Quad>(graphA: Q[], graphB: Q[]): IBijection {
  // Check if all (non-blanknode-containing) quads in the two graphs are equal.
  // We do this by creating a hash-based index for both graphs.
  const nonBlankIndexA: {[quad: string]: boolean} = indexGraph(getQuadsWithoutBlankNodes(graphA));
  const nonBlankIndexB: {[quad: string]: boolean} = indexGraph(getQuadsWithoutBlankNodes(graphB));
  if (Object.keys(nonBlankIndexA).length !== Object.keys(nonBlankIndexB).length) {
    return null;
  }
  for (const key in nonBlankIndexA) {
    if (nonBlankIndexA[key] !== nonBlankIndexB[key]) {
      return null;
    }
  }

  // Pre-process data that needs to be present in each iteration of getBijectionInner.
  const blankQuadsA: Q[] = uniqGraph(getQuadsWithBlankNodes(graphA));
  const blankQuadsB: Q[] = uniqGraph(getQuadsWithBlankNodes(graphB));
  const blankNodesA: RDF.BlankNode[] = getGraphBlankNodes(graphA);
  const blankNodesB: RDF.BlankNode[] = getGraphBlankNodes(graphB);

  return getBijectionInner(blankQuadsA, blankQuadsB, blankNodesA, blankNodesB);
}

export function getBijectionInner<Q extends RDF.BaseQuad = RDF.Quad>(
  blankQuadsA: Q[], blankQuadsB: Q[], blankNodesA: RDF.BlankNode[], blankNodesB: RDF.BlankNode[],
  groundedHashesA: TermHashes = new Map(), groundedHashesB: TermHashes = new Map()): IBijection {
  // Hash every term based on the signature of the quads if appears in.
  const [hashesA, ungroundedHashesA] = hashTerms(blankQuadsA, blankNodesA, groundedHashesA);
  const [hashesB, ungroundedHashesB] = hashTerms(blankQuadsB, blankNodesB, groundedHashesB);

  // Break quickly if a graph contains a grounded node that is not contained in the other graph.
  if (hashesA.size !== hashesB.size) {
    return null;
  }
  const groundedHashValuesB = new Set(hashesB.values());
  for (const hashA of hashesA.values()) {
    if (!groundedHashValuesB.has(hashA)) {
      return null;
    }
  }

  // Map the blank nodes from graph A to the blank nodes of graph B using the created hashes.
  // Grounded hashes will also be equal, but not needed here, we will need them in the next recursion
  // (as we only recurse on grounded nodes).
  let bijection: IBijection = {};
  for (const blankNodeA of blankNodesA) {
    const blankNodeAString: string = termToString(blankNodeA);
    const blankNodeAHash = ungroundedHashesA.get(blankNodeAString);
    for (const [ blankNodeBString, blankNodeBHash ] of ungroundedHashesB) {
      if (blankNodeBHash === blankNodeAHash) {
        bijection[blankNodeAString] = blankNodeBString;
        ungroundedHashesB.delete(blankNodeBString);
        break;
      }
    }
  }

  // Check if all nodes from graph A and B are present in the bijection,
  // if not, speculatively mark pairs with matching ungrounded hashes as bijected, and recurse.
  if (!arraysEqual(Object.keys(bijection).sort(), blankNodesA.map(termToString).sort())
    || !arraysEqual(Object.values(bijection).sort(), blankNodesB.map(termToString).sort())) {
    // I have not yet been able to find any pathological cases where this code is reached.
    // This may be removable, but let's wait until someone proves that.
    bijection = null;

    for (const blankNodeA of blankNodesA) {
      // Only replace ungrounded node hashes
      const blankNodeAString: string = termToString(blankNodeA);
      if (!hashesA.has(blankNodeAString)) {
        for (const blankNodeB of blankNodesB) {
          // Only replace ungrounded node hashes
          const blankNodeBString: string = termToString(blankNodeB);
          if (!hashesB.has(blankNodeBString)) {
            if (ungroundedHashesA.get(blankNodeAString) === ungroundedHashesB.get(blankNodeBString)) {
              const hash: number = hashNumber(blankNodeAString);
              bijection = getBijectionInner(blankQuadsA, blankQuadsB, blankNodesA, blankNodesB,
                new Map(hashesA).set(blankNodeAString, hash), new Map(hashesB).set(blankNodeBString, hash));
            }
          }
        }
      }
    }
  }

  return bijection;

}

function arraysEqual(array1: any[], array2: any[]) {
  if (array1.length !== array2.length) {
    return false;
  }
  for (let i = array1.length; i--;) {
    if (array1[i] !== array2[i]) {
      return false;
    }
  }

  return true;
}

/**
 * Get all quads with blank nodes.
 * @param {Quad[]} graph An array of quads.
 * @return {Quad[]} An array of quads with blank nodes
 */
export function getQuadsWithBlankNodes<Q extends RDF.BaseQuad = RDF.Quad>(graph: Q[]): Q[] {
  return graph.filter((quad: Q) => someTerms(quad, (value: RDF.Term) => {
    return value.termType === 'BlankNode'
      || (value.termType === 'Quad' && getTermsNested(value).some(term => term.termType === 'BlankNode'));
  }));
}

/**
 * Get all quads without blank nodes.
 * @param {Quad[]} graph An array of quads.
 * @return {Quad[]} An array of quads without blank nodes
 */
export function getQuadsWithoutBlankNodes<Q extends RDF.BaseQuad = RDF.Quad>(graph: Q[]): Q[] {
  return graph.filter((quad: Q) => everyTerms(quad, (value: RDF.Term) => {
    return value.termType !== 'BlankNode'
      && !(value.termType === 'Quad' && getTermsNested(value).some(term => term.termType === 'BlankNode'));
  }));
}

/**
 * Create a hash-based index of the given graph.
 * @param {Quad[]} graph An array of quads, the order does not matter.
 * @return {{[p: string]: boolean}} A hash-based datastructure representing the graph.
 */
export function indexGraph<Q extends RDF.BaseQuad = RDF.Quad>(graph: Q[]): {[quad: string]: boolean} {
  const index: {[quad: string]: boolean} = {};
  for (const quad of graph) {
    index[JSON.stringify(quadToStringQuad(quad))] = true;
  }
  return index;
}

/**
 * Create a graph from the given hash-based index.
 * @param {{[p: string]: boolean}} indexedGraph A hash-based datastructure representing the graph.
 * @return {Quad[]} An array of quads, the order does not matter.
 */
export function deindexGraph<Q extends RDF.BaseQuad = RDF.Quad>(indexedGraph: {[quad: string]: boolean}): Q[] {
  return Object.keys(indexedGraph).map((str) => stringQuadToQuad(JSON.parse(str)));
}

/**
 * Unique-ify the given RDF graph based on strict equality.
 * The output graph will consist of new quad and term instances.
 * @param {Quad[]} graph An input graph.
 * @return {Quad[]} The input graph without duplicates.
 */
export function uniqGraph<Q extends RDF.BaseQuad = RDF.Quad>(graph: Q[]): Q[] {
  return deindexGraph(indexGraph(graph));
}

/**
 * Find all blank nodes in the given graph.
 * @param {Quad[]} graph An array of quads.
 * @return {BlankNode[]} A list of (unique) blank nodes.
 */
export function getGraphBlankNodes<Q extends RDF.BaseQuad = RDF.Quad>(graph: Q[]): RDF.BlankNode[] {
  return uniqTerms(graph.map((quad: Q) => getBlankNodes(getTermsNested(quad)))
    .reduce((acc: RDF.BlankNode[], val: RDF.BlankNode[]) => acc.concat(val), []));
}

/**
 * Create term hashes for the given set of quads and blank node terms.
 *
 * @param {Quad[]} quads A set of quads.
 * @param {Term[]} terms Blank node terms.
 * @param {TermHashes} groundedHashes Grounded term hashes that are used to create more specific signatures
 *                                   of other terms, because they are based on non-blank nodes and grounded blank nodes.
 * @return {[TermHashes]} A tuple of grounded and ungrounded hashes.
 */
export function hashTerms<Q extends RDF.BaseQuad = RDF.Quad>(quads: Q[], terms: RDF.Term[], groundedHashes: TermHashes):
  [TermHashes, TermHashes] {
  const hashes: TermHashes = new Map(groundedHashes);
  const ungroundedHashes: TermHashes = new Map();
  let hashNeeded: boolean = true;

  // Iteratively mark nodes as grounded.
  // If a node is marked as grounded, then the next iteration can lead to new grounded states
  while (hashNeeded) {
    const initialGroundedNodesCount: number = hashes.size;
    for (const term of terms) {
      const termString: string = termToString(term);
      if (!hashes.has(termString)) {
        const [grounded, hash] = hashTerm(term, quads, hashes);
        if (grounded) {
          hashes.set(termString, hash);
        }
        ungroundedHashes.set(termString, hash);
      }
    }

    // All terms that have a unique hash at this point can be marked as grounded
    const uniques: Map<number, string | boolean> = new Map();
    for (const [ termKey, hash ] of ungroundedHashes) {
      if (uniques.get(hash) === undefined) {
        uniques.set(hash, termKey);
      } else {
        uniques.set(hash, false);
      }
    }
    for (const [ hash, value ] of uniques) {
      if (value) {
        hashes.set(<string> value, hash);
      }
    }

    // Check if the loop needs to terminate
    hashNeeded = initialGroundedNodesCount !== hashes.size;
  }

  return [ hashes, ungroundedHashes ];
}

/**
 * Generate a hash for the given term based on the signature of the quads it appears in.
 *
 * Signatures are made up of grounded terms in quads that are associated with a term,
 * i.e., everything except for ungrounded blank nodes.
 * The hash is created by hashing a sorted list of each quad's signature,
 * where each quad signature is a concatenation of the signature of all grounded terms.
 *
 * Terms are considered grounded if they are a member in the given hash AND if they are not the given term.
 *
 * @param {Term} term The term to get the hash around.
 * @param {Quad[]} quads The quads to include in the hashing.
 * @param {TermHashes} hashes A grounded term hash object.
 * @return {[boolean , number]} A tuple indicating if the given term is grounded in all the given quads, and the hash.
 */
export function hashTerm<Q extends RDF.BaseQuad = RDF.Quad>(term: RDF.Term, quads: Q[], hashes: TermHashes):
  [boolean, number] {
  const quadSignatures = [];
  let grounded: boolean = true;
  for (const quad of quads) {
    const terms = getTermsNested(quad);
    if (terms.some((quadTerm: RDF.Term) => quadTerm.equals(term))) {
      quadSignatures.push(quadToSignature(quad, hashes, term));
      for (const quadTerm of terms) {
        if (!isTermGrounded(quadTerm, hashes) && !quadTerm.equals(term)) {
          grounded = false;
        }
      }
    }
  }
  const hash: number = hashNumber(quadSignatures.sort().join(''));
  return [ grounded, hash ];
}

/**
 * Create a number hash.
 * @param {string} data Something to hash.
 * @return {string} A hash string.
 */
export function hashNumber(data: string): number {
  return MurmurHash3().hash(data).result();
}

/**
 * Convert the given quad to a string signature so that it can be used in the hash structure.
 * @param {Quad} quad A quad.
 * @param {TermHashes} hashes A grounded term hash object.
 * @param {Term} term A target term to compare with.
 * @return {string} A string signature.
 */
export function quadToSignature<Q extends RDF.BaseQuad = RDF.Quad>(quad: Q, hashes: TermHashes, term: RDF.Term) {
  return getTerms(quad).map((quadTerm: RDF.Term) => termToSignature(quadTerm, hashes, term)).join('|');
}

/**
 * Convert the given term to a string signature so that it can be used in the hash structure.
 * @param {Term} term A term.
 * @param {TermHashes} hashes A grounded term hash object.
 * @param {Term} target A target term to compare with.
 * @return {string} A string signature.
 */
export function termToSignature(term: RDF.Term, hashes: TermHashes, target: RDF.Term): string {
  if (term.equals(target)) {
    return '@self';
  } else if (term.termType === 'BlankNode') {
    return hashes.get(termToString(term))?.toString() ?? '@blank';
  } else if (term.termType === 'Quad') {
    return `<${quadToSignature(term, hashes, target)}>`;
  } else {
    return termToString(term);
  }
}

/**
 * Check if a term is grounded.
 *
 * A term is grounded if it is not a blank node
 * or if it included in the given hash of grounded nodes.
 *
 * @param {Term} term A term.
 * @param {TermHashes} hashes A grounded term hash object.
 * @return {boolean} If the given term is grounded.
 */
export function isTermGrounded(term: RDF.Term, hashes: TermHashes): boolean {
  return (
    term.termType !== 'BlankNode'
    && !(term.termType === 'Quad' && getTermsNested(term).some(subTerm => !isTermGrounded(subTerm, hashes)))
  ) || hashes.has(termToString(term));
}

/**
 * Hashes of terms, keyed by their string representation.
 */
export type TermHashes = Map<string, number>;

export interface IBijection {
  [nodeA: string]: string;
}
