/* Generate partition clauses for alpha<=5, n=14: all set partitions into
 * <=5 classes of size <=maxsize (argv[2], default 4), skipping classes containing a fixed claw edge
 * (0,3),(1,3),(2,3) (clause would be trivially true). Clause = OR of edge
 * vars over monochromatic pairs, excluding fixed nonedges (0,1),(0,2),(1,2).
 * Usage: gen_partitions2 MAPFILE [MAXSIZE]  (map: 91 lines "u v id", u<v)
 * Output: clauses to stdout; count to stderr. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int eid[14][14];
static int assign_[14], csize[5], cmask[5];
static long long count = 0;
static int maxsize = 4;
static char buf[1 << 20];
static void emit(void) {
  int pos = 0;
  for (int u = 0; u < 14; u++)
    for (int v = u + 1; v < 14; v++) {
      if (assign_[u] != assign_[v]) continue;
      if (u == 0 && (v == 1 || v == 2)) continue;
      if (u == 1 && v == 2) continue;
      pos += sprintf(buf + pos, "%d ", eid[u][v]);
    }
  if (pos == 0) return;
  sprintf(buf + pos, "0\n");
  fputs(buf, stdout);
  count++;
}
static void rec(int v, int nclasses) {
  if (v == 14) { emit(); return; }
  int lim = nclasses < 5 ? nclasses + 1 : 5;
  for (int c = 0; c < lim; c++) {
    if (csize[c] >= maxsize) continue;
    /* fixed edges: 3 not with 0,1,2 */
    if (v == 3 && (cmask[c] & 0x7)) continue;
    assign_[v] = c; csize[c]++; cmask[c] |= (1 << v);
    rec(v + 1, c == nclasses ? nclasses + 1 : nclasses);
    csize[c]--; cmask[c] &= ~(1 << v);
  }
}
int main(int argc, char **argv) {
  if (argc > 2) maxsize = atoi(argv[2]);
  FILE *f = fopen(argv[1], "r");
  int u, v, id;
  while (fscanf(f, "%d %d %d", &u, &v, &id) == 3) eid[u][v] = eid[v][u] = id;
  fclose(f);
  rec(0, 0);
  fprintf(stderr, "partition clauses: %lld\n", count);
  return 0;
}
