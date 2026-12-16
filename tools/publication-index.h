/* Batch HTML generation for one verified database. Included by mmcmds.c.
   The native tracer follows only essential steps. Compute the same axiom
   closure in source order, once per proof, using its own step flags. */
static long *axioms, *ordinal;
static long nAxioms, words;
static uint64_t *traces;

static uint64_t *rowFor(long stmt) {
  return traces + (size_t)words * g_Statement[stmt].pinkNumber;
}

static void prepareTraces(void) {
  axioms = calloc(g_statements+1, sizeof(long));
  ordinal=calloc(g_statements+1, sizeof(long));
  if (!axioms || !ordinal) exit(2);
  for (long s=1; s<=g_statements; s++)
    if (g_Statement[s].type==a_) { ordinal[s]=nAxioms; axioms[nAxioms++]=s; }
  words=(nAxioms+63)/64;
  traces=calloc((size_t)g_Statement[g_statements].pinkNumber+1, words*sizeof(uint64_t));
  if (!traces) exit(2);
  for (long i=0; i<nAxioms; i++)
    rowFor(axioms[i])[i/64] |= (uint64_t)1 << (i%64);
}

static void recordTrace(long stmt, const nmbrString *proof, long steps) {
  uint64_t *row=rowFor(stmt);
  nmbrString_def(essential);
  nmbrLet(&essential, nmbrGetEssential(proof));
  for (long i=0; i<steps; i++) {
    if (!essential[i]) continue;
    long ref=proof[i];
    if (ref<0 && ref>-1000) exit(3); /* no incomplete proofs */
    if (ref<=0 || (g_Statement[ref].type!=a_ && g_Statement[ref].type!=p_)) continue;
    if (ref>=stmt) exit(4);
    const uint64_t *prior=rowFor(ref);
    for (long j=0; j<words; j++) row[j]|=prior[j];
  }
  free_nmbrString(essential);
}

static void showTrace(long stmt, vstring *flags) {
  let(flags,string(nAxioms,'N'));
  const uint64_t *row=rowFor(stmt);
  for (long i=0; i<nAxioms; i++)
    if (row[i/64] & ((uint64_t)1 << (i%64))) (*flags)[i]='Y';
}
