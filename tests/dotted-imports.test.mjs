// Read-only API regression: BASE=http://localhost:3123 node --test tests/dotted-imports.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
const BASE = process.env.BASE ?? "http://localhost:3123";
const IMPORT = "import FormalConjectures.Arxiv.«math.0608009».DixmierConjecture";
for (const dimension of ["one", "two"]) {
  test(`Dixmier ${dimension}: generated imports quote the arXiv directory`, async () => {
    const id = `Arxiv.math.0608009.dixmier_conjecture.variants.dimension_${dimension}`;
    const response = await fetch(`${BASE}/api/problems/${id}`);
    assert.equal(response.status, 200);
    const problem = await response.json();
    for (const key of ["skeleton", "disproofSkeleton", "reductionSkeleton"]) {
      assert.equal(problem[key]?.split("\n")[0], IMPORT, `${id} ${key}`);
    }
  });
}
