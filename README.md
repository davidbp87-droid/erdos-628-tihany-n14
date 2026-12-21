# Erdős #628 — Erdős–Lovász Tihany, par (2,5)

## Enunciado
Conjetura de Erdős–Lovász Tihany (1966): si $\chi(G)=s+t-1>\omega(G)$ con
$s,t\ge2$, existen subgrafos disjuntos con $\chi\ge s$ y $\chi\ge t$.
Pares resueltos en general: solo $(2,2),(2,3),(2,4),(3,3),(3,4),(3,5)$
(Brown–Jung 1969; Mozhan 1987; Stiebitz 1987). Primer par abierto: $(2,5)$,
es decir $\chi(G)=6$, $\omega(G)\le5$ (de hecho $\le4$, ver abajo), ¿existen
subgrafos disjuntos con $\chi\ge2$ y $\chi\ge5$?

Equivalencia $(2,5)$: un subgrafo con $\chi\ge2$ es una arista $uv$; el par
existe sii alguna arista cumple $\chi(G-\{u,v\})\ge5$. Contraejemplo:
$\chi(G)=6$, sin $K_6$, y $\chi(G-\{u,v\})\le4$ para **toda** arista $uv$,
i.e. $G$ **doble-crítico** no completo (conjetura de grafos doble-críticos,
abierta para $k\ge6$; verificada $k\le5$).

Llamamos arista **mala** (split) a $uv$ con $\chi(G-\{u,v\})\ge5$
(no 4-coloreable). Contraejemplo = 0 aristas malas.

## Condiciones necesarias conocidas (contraejemplo no completo, k=6)
- $\omega(G)\le4$: ningún $K_{k-1}$ (Kawarabayashi–Pedersen–Toft 2010, Prop. 3.1).
- $\delta(G)\ge8=k+2$ (Lui 2008; KPT dan $\ge k+1$ en general).
- $n\ge14$ (Lui; censo computacional: ninguno con $n\le13$ — Kriesell–Pedersen
  $\le12$ con Sage/geng; hilo erdosproblems.com/forum/thread/628, 2026: $n=13$,
  $k=6,7$ cerrado con $1.24\times10^{10}$ grafos generados).
- 6-conexo, contiene menor $K_6$ (KPT 2010).
- $\alpha(G)\ge3$: el caso $\alpha=2$ está probado para todo par
  (Balogh–Kostochka–Prince–Stiebitz 2009).
- Contiene garra (claw) inducida: caso claw-free $\chi=6$ probado
  (Huang–Yu; en general $\chi\le8$ claw-free).
- Contiene hueco par (even hole): caso even-hole-free probado (Song 2026).
- No es quasi-line ni grafo de líneas (Kostochka–Stiebitz; BKPS).

## Familias semilla evaluadas (χ exacto por SAT, aristas malas exactas)
Ver `results/seeds.json`, `results/seeds2.json`. Resumen:
- **Join de dos ciclos impares** $C_\ell\vee C_\ell$: $\chi=6$, $\omega=4$,
  malas = exactamente las $2\ell$ aristas de los ciclos; todas las cruzadas
  son buenas. Fracción mala $2/(\ell+2)\to0$ (KPT ya notaban esto), pero el
  conteo absoluto crece. $C_7\vee C_7$: $n=14$, malas $14/63$ — el candidato
  con $n$ mínimo posible y $\alpha=3$, $\delta=9$.
- Circulares $K_{11/2},K_{16/3},K_{21/4},K_{26/5}$: $\chi=6$, $\omega=5$,
  **todas** las aristas malas.
- Kneser $KG_{8,2}$, Schrijver $SG_{8,2}$: $\chi=6$, $\omega=4$, todas malas.
- Joins $K_2\vee H$ ($H$ 4-crítico: Grötzsch, Chvátal, rueda impar):
  malas = aristas internas de $H$ con $\chi(H-uv)\ge3$ (casi todas);
  $K_1\vee M_5$: $71/94$ malas. En general un join $K_a\vee H$ doble-crítico
  forzaría $H$ doble-crítico de $\chi$ menor $\Rightarrow H$ completa
  $\Rightarrow\omega=6$: los joins puros nunca funcionan.
- Blow-ups: todas malas (queda copia inducida de la base tras borrar 2 vértices).
- Núcleos 6-críticos aleatorios: fracción mala típica $>0.85$, $\omega=5$.

## Búsqueda SAT exacta n=14 (`sat_search.py`, `sat_search2.py`, `sat_alpha3.py`)
Codificación: variables de arista; sin $K_5$; $8\le\deg\le11$; garra fija
(hojas 0,1,2 independientes, centro 3); doble-criticidad con coloración
auxiliar de 4 colores de $V\setminus\{a,b\}$ por cada par $(a,b)$ condicionada
a que $ab$ sea arista. $\chi\ge6$ por CEGIS (cortes de coloraciones 5-colores,
$G-v$ no 4-coloreable, $G-e$ no 4-coloreable).
- CEGIS simple: 1266 iteraciones/90s sin cerrar; candidatos siempre
  5-coloreables con $m\approx60$. Multi-corte (100 coloraciones/iter):
  528 iteraciones, 173k cortes/105s, sin cerrar. Obstrucción: los cortes de
  partición son débiles frente a grafos densos 5-coloreables.
- Caso $\alpha\le3$ exacto en una sola instancia: toda 5-coloración tendría
  clases de tamaños $3,3,3,3,2$; se añaden las $847\,000$ cláusulas de
  partición no triviales (de $1\,401\,400$). En curso (`results/sat_alpha3.log`).
- $\alpha=4$: $20\,495\,475$ particiones — demasiadas para cláusulas directas.
  $\alpha\ge6$ imposible en $n=14$ (argumento: conjunto independiente $I$,
  $|I|=6$ fuerza adyacencia total a los 8 externos; $\chi=1+\chi(\text{ext})$,
  y aristas externas exigirían externo doble-crítico 5 $\Rightarrow K_5$).
  Quedan $\alpha=4,5$ como casos duros de $n=14$.

## Recocido (`anneal.py`)
Evaluador incremental SAT con supuestos (conteo exacto de malas + 5-coloreable
+ $K_5$ en una instancia). Semillas $C_\ell\vee C_\ell$. En curso
(`results/anneal_long.log`).

## Referencias
- erdosproblems.com/628; erdosproblemaday.com/report/628 (2026-07-27).
- Kawarabayashi, Pedersen, Toft, Electron. J. Combin. 17 (2010) R87.
- Huang, Yu, nota doble-crítico claw-free $\chi=6$; Huang–Yu 2016.
- Balogh, Kostochka, Prince, Stiebitz 2009 ($\alpha=2$, quasi-line).
- Longbrake–Tariq, Discrete Math. 349 (2026) 114770 (survey pares resueltos).
- Song 2026, arXiv:2607.20376 (even-hole-free).

## Actualización final de la sesión (2026-12-20)
- Recocido desde $C_9\vee C_9$: estancado en 18 malas (1000+ pasos); todo flip
  simple o baja $\chi$ a 5 (borrar arista de ciclo), o no cambia el conteo.
  Borrar incluso un matching de aristas cruzadas del join baja $\chi$ a 5
  (`pattern_join.py`, todos los patrones probados); compensar con cuerdas
  crea $K_6$ y 100% aristas malas. El join es rígido.
- Recocido desde candidato SAT doble-crítico $n=14$ (0 malas pero $\chi=4$,
  $\alpha=6$, estructura rígida: conjunto independiente de 6 adyacente a todo
  el exterior): 800 pasos sin bajar del objetivo inicial.
- $\alpha\ge6$ imposible en $n=14$ para un contraejemplo (prueba en el texto
  principal); se añadió $\alpha\le5$ a la codificación CEGIS. Aun así:
  1040 iteraciones, 445k cortes, candidatos siempre con $\ge200$
  5-coloraciones. La obstrucción es que doble-criticidad + $\delta\ge8$ +
  sin $K_5$ es fácil de satisfacer con $\chi\le5$; forzar $\chi=6$ es la
  parte coNP dura y los cortes de partición apenas muerden.
- Instancia exacta $\alpha\le3$, $n=14$ (847k cláusulas de partición):
  construida en 47s, Cadical seguía resolviendo tras >18 min sin resultado
  (el interrupt por timer no detuvo al solver). Queda corriendo en segundo
  plano; resultado en `results/sat_alpha3_n14.json` cuando termine.
  UNSAT ahí certificaría: sin contraejemplo con $n=14$, $\alpha=3$.
  Quedarían $\alpha=4$ (20.5M particiones, inviable directo) y $\alpha=5$.
- Verificación independiente (`verify.py`, Glucose42): $C_7\vee C_7$
  $\chi=6,\omega=4,\alpha=3$, malas $14/63$; $C_{13}\vee C_{13}$ malas
  $26/195$; $K_2\vee W_5$ malas $5/23$ pero $\omega=5,\alpha=2$.

## Actualización 2026-12-20/21 — α=3, n=14 CERRADO (UNSAT certificado)
La instancia exacta α≤3 original (`sat_alpha3.py`, Cadical195 sin simetría)
murió con la sesión anterior: sin proceso ni `results/sat_alpha3_n14.json`;
log detenido tras construir 847000 cláusulas de partición.
Nueva codificación `solve_alpha3_v2.py`: base anterior (sin K5, 8≤deg≤11,
garra fija, doble-criticidad, α≤3, particiones 3,3,3,3,2) + ruptura de
simetría (orden lex de patrones hacia la garra para vértices 4..13,
orden de grados deg(4)≥…≥deg(13), deg(0)≥deg(1)≥deg(2)) + cortes de
6-conexidad CEGIS (no hicieron falta: UNSAT en iteración 1 en todos los
casos) + caso deg(3)∈{8,9,10,11}. Para deg(3)=8,9 se añadió además:
clases de color de G−{a,b} de tamaño exactamente 3 y a,b tocan los 4
colores (válido si ab arista: 12 vértices, clases independientes ≤α=3;
si a no tocara un color, 5-coloración de G se extiende).
Resultados (Cadical195, con prueba DRAT y CNF exportados):
- deg(3)=11: UNSAT, 18s, 894482 cláusulas, 1010659 líneas DRAT.
  **drat-trim: s VERIFIED** (218s; núcleo 5349 cláusulas).
- deg(3)=10: UNSAT, 43s (codificación sin clases exactas), 1164667 líneas.
- deg(3)=8: UNSAT, 443s de solve (583s total), 1002298 cláusulas,
  3881766 líneas DRAT.
- deg(3)=9: UNSAT, 623s de solve (690s total), 1002282 cláusulas,
  3977331 líneas DRAT.
Archivos `results/alpha3_deg{8,9,10,11}.{json,cnf,drat}`,
hashes en `results/alpha3_sha256.txt`, verificador `drat-trim-bin`
(compilado de marijnheule/drat-trim). Pendiente: pasar drat-trim a
deg 8,9,10 (deg 11 ya verificado).
**Conclusión: no hay contraejemplo (2,5) con n=14 y α=3**
(módulo condiciones necesarias citadas: ω≤4, δ≥8, garra, α≥3).
Quedan en n=14: α=4 y α=5 (α≥6 imposible, ver arriba).
α=4: CEGIS mejorado en `cegis_alpha4.py` (simetría + orden de grados +
coloraciones canónicas por partición + cortes G−v, G−e y conexidad),
casos deg(3)=8..11 en curso; candidatos típicos m≈57-61, ~50
particiones 5-coloreables por candidato, sin cerrar aún. La vía exacta
por particiones α=4 serían ~8.4M cláusulas (tipos 4,4,4,1,1 / 4,3,3,3,1 /
4,4,3,3,0 / 4,4,4,2,0 / 3,3,3,3,2), posible siguiente paso.
α=4 CEGIS: deg(3)=11 llegó a iter 110 / 12374 cortes y deg(3)=10 a
iter 235 / 29461 cortes, con coste por iteración creciendo a 25-50s;
se detuvo por no converger. Vía exacta α=4 lanzada: particiones en
≤5 clases de tamaño ≤4 generadas en C (`gen_partitions.c`, 11479475
cláusulas, `results/partitions_alpha4.cnf`), base con clases de
G−{a,b} ≤4 y toque de colores (`gen_alpha4_cnf.py`). Caso deg(3)=11:
CNF 54707 vars / 11626238 cláusulas
(`results/alpha4_deg11_exact.cnf`), Kissat 4.0.5 (`kissat-bin`) con
prueba DRAT en curso al cerrar esta nota (límite 3300s,
`run_alpha4_deg11.sh`, log `results/alpha4_deg11_exact.log`).

## Auditoría adversarial 2026-12-21 — HUECO en la ruptura de simetría
- drat-trim: deg(3)=10 **s VERIFIED** (335s pared bajo throttling;
  núcleo 2033/894514 cláusulas). deg 8/9 en curso
  (`results/alpha3_drat_trim.log`). Esto verifica las CNF tal cual están
  codificadas, NO la validez de la codificación.
- **Hueco**: `solve_alpha3_v2.py` impone a la vez orden lex descendente
  de patrones hacia la garra (vértices 4..13) y orden descendente de
  grados deg(4)≥…≥deg(13). En general ninguna permutación satisface
  ambas: basta un par con patrón mayor y grado menor
  (`audit_symmetry3.py` encuentra grafos que cumplen las condiciones
  elementales —sin K5, 8≤deg≤11, garra, α≤3— con p.ej. patrón 1111
  grado 8 y patrón 1110 grado 10; ese par impide satisfacer ambos
  órdenes a la vez). No hay argumento de que doble-criticidad+χ≥6
  fuercen monotonía patrón/grado. Por tanto el UNSAT α=3 anterior
  **no certifica** la ausencia de contraejemplo n=14, α=3 hasta
  rehacerlo con una sola ruptura (solo patrones, o solo grados; el
  orden de grados de las hojas 0,1,2 sí es compatible con patrones:
  permutar hojas primero, luego ordenar el resto por patrón).
  La misma objeción afecta a la CNF exacta α=4 en curso
  (`gen_alpha4_cnf.py` usa el mismo `build`): un UNSAT ahí tampoco
  certificaría; un SAT sí daría candidato verificable directamente.
- Reparación preparada: `solve_alpha3_v2.py --no-degree-order-rest`
  (y `--deg-max` configurable). Pendiente re-ejecutar α=3
  deg(3)=8..11 solo-patrones con DRAT.
- deg≤11: no se sigue de las condiciones elementales
  (`audit_deg12.py`: SAT con deg=12 cumpliéndolas), pero es el hecho
  estándar citado por KPT 2010 (ningún vértice de grado n−2 en un
  grafo k-crítico; doble-crítico ⇒ vértice-crítico; grado n−1 daría
  doble-crítico 5 en 13 vértices). Falta citarlo explícitamente como
  condición necesaria externa.
- Resto de la codificación auditado sin huecos: sin K5 (ω≤4, KPT),
  δ≥8 (Lui), garra (Huang–Yu claw-free), α≤3, coloraciones
  doble-críticas por par, clases de G−{a,b} de tamaño ≤α y toque de
  los 4 colores por a y b (válido: si a no tocara un color, se
  extiende a 5-coloración), particiones 3,3,3,3,2 (α=3) y ≤5 clases
  ≤4 (α=4, `gen_partitions.c` correcto), indicadores de grado exactos.
- drat-trim α=3 completado: deg10 VERIFIED (335s), deg8 VERIFIED
  (414s), deg9 VERIFIED (1475s pared, throttling), deg11 ya verificado.
  Hashes `results/alpha3_sha256.txt` comprobados OK. (Verifica las CNF
  codificadas; ver hueco de simetría arriba.)
- α=4 exacto deg(3)=11: Kissat terminó **s UNKNOWN** (934s proceso,
  927s en preprocess/probe/congruence, 0 conflictos, sin búsqueda;
  log `results/alpha4_deg11_exact.log`). No SAT ni UNSAT. Opciones:
  desactivar preproceso de Kissat, Cadical, y sobre todo regenerar con
  codificación reparada (sin orden de grados del resto).
- Reparación α=3 en curso (`run_alpha3_repaired.sh`, log
  `results/alpha3r.log`): solo-patrones, deg(3)=11 ya UNSAT
  (75s total, 1060932 líneas DRAT, `results/alpha3r_deg11.*`);
  deg10/8/9 + drat-trim de los cuatro a continuación.
- Reparación α=3 avance 2026-12-21 01:08 UTC: deg11 UNSAT (75s),
  deg10 UNSAT (47s), deg8 UNSAT (1398s pared, 5878893 líneas DRAT);
  deg9 en curso y drat-trim de los cuatro reparados en cola
  (`run_alpha3_repaired.sh`, log `results/alpha3r.log`). Hasta que
  deg9 cierre y los DRAT reparados verifiquen, α=3 n=14 sigue
  **no certificado** por el hueco de simetría.
- Reparación α=3 completa en solve 2026-12-21 01:15 UTC: deg9 UNSAT
  (409s, 3874119 líneas). Los cuatro casos solo-patrones UNSAT;
  drat-trim reparado en curso (deg11 primero).
- **α=3, n=14 CERTIFICADO (reparado) 2026-12-21 01:38 UTC**: los
  cuatro casos deg(3)=8,9,10,11 solo-patrones UNSAT y drat-trim
  **s VERIFIED** en los cuatro (70s/49s/602s/652s). Hashes en
  `results/alpha3r_sha256.txt`, comprobados OK. Conclusión: no hay
  contraejemplo (2,5) con n=14 y α=3, módulo condiciones necesarias
  externas citadas (ω≤4 KPT, δ≥8 Lui, garra Huang–Yu, α≥3 BKPS,
  deg≤11 = ningún vértice de grado n−2 en grafo k-crítico, KPT).
  Quedan n=14 α=4 (UNKNOWN, ver arriba; regenerar reparado) y α=5.

## Actualización 2026-12-21 — α=4 y α=5, n=14 CERRADOS (UNSAT certificado); n=14 completo
Codificación reparada (solo orden lex de patrones 4..13 + orden de grados
de hojas 0,1,2; sin orden de grados del resto) regenerada para α=4
exacto por particiones (11.479.475 cláusulas, `gen_alpha4_cnf.py`,
`results/alpha4r_deg11_exact.cnf`, `results/partitions_alpha4.cnf`):
deg(3)=11 UNSAT con Kissat `--preprocess=0 --congruence=0`
(4097 conflictos, 32s proceso). deg(3)=10/9/8 sin cláusulas extra no
cerraron (4,47M/0,59M/0,28M conflictos al detenerlos).

Cláusulas extra válidas añadidas (`build(..., extra_kpt=True)` en
`solve_alpha3_v2.py`, ~69k cláusulas):
- unidades de la columna del centro (prefijo por orden lex + deg(3));
- |N(a)∩N(b)|≥4 para todo par (KPT Cor. 3.1 si arista; palomar
  deg≥8 en 12 vértices si no arista);
- vecino común de a,b en cada clase de color de G−{a,b} (KPT Cor. 3.1);
- simetría de colores por primera aparición en las 91 coloraciones
  c[a,b] (permutar colores; no se impone orden por tamaño);
- A(xy)=N(x)\N[y] sin tamaño 1, forma débil (KPT Props. 3.7/3.8);
- α(N(v))≤3 si deg(v)=8 (KPT Prop. 3.10: α(N(v))≤deg(v)−5);
- m≤73 (Turán sin K5);
- 5-coloraciones auxiliares de G−v (clases ≤α, v toca los 5 colores,
  primera aparición): existen coloreando G−{v,u} con 4 colores y u con
  el quinto; el toque sigue de χ(G)=6;
- existencia de conjunto independiente de tamaño α por posiciones
  (válido combinado con α<α ya certificado: α=3 reparado para α=4;
  α≤4 para α=5).

Con extra, α=4 exacto por particiones: deg(3)=10/9/8 UNSAT
(826/734/350 conflictos, ~8s proceso, `results/alpha4v2_deg*_exact.*`).
α=5 exacto por particiones (21.214.004 cláusulas ≤5 clases tamaño ≤5,
`gen_partitions2.c`, `results/partitions_alpha5.cnf`,
`gen_alpha5_cnf.py`): deg(3)=11/10/9/8 UNSAT
(558/869/834/255 conflictos, 13–17s proceso,
`results/alpha5_deg*_exact.*`). Los DRAT exactos (237–513 MB binarios,
~10,8M borrados) no se pasaron por drat-trim: demasiado grandes/lentos.

Certificado principal, mucho menor: la base con extra **sin** cláusulas
de partición ya es UNSAT en los 8 casos (`cegis_kpt.py`, Cadical195,
iteración 1, 0 cortes CEGIS necesarios; CNF ~215k/208k cláusulas,
pruebas DRAT 61k–138k líneas). drat-trim **s VERIFIED** en los 8
(núcleos 1276–3829 cláusulas, 4,5–7,0s):
`results/alpha{4,5}cegis_deg{8,9,10,11}.{cnf,drat,json}`,
logs `*_drat_trim.log`, hashes en `results/alpha45cegis_sha256.txt`
(comprobados OK). Las particiones son redundantes dada la base extra;
los UNSAT exactos por particiones quedan como corroboración.

**Conclusión: no hay contraejemplo (2,5) con n=14** — α≤2 (BKPS),
α=3 (certificado reparado), α=4 y α=5 (arriba), α≥6 imposible —
módulo condiciones necesarias externas citadas (ω≤4 y deg≤11 KPT,
δ≥8 Lui, garra Huang–Yu, α≥3 BKPS, y las props. KPT de las cláusulas
extra). Siguiente orden posible: n=15.

## Actualización 2026-12-21 — n=15 CERRADO (UNSAT certificado, 25 casos)
Codificación generalizada en `solve_n15.py` (base extra KPT de n=14,
sin cláusulas de partición; CEGIS de particiones/conexidad disponible
pero no necesario: UNSAT en iteración 1 en todos los casos).
Constantes re-derivadas para n=15:
- 8≤deg≤12 (δ≥8 Lui; deg≤n−3: ningún vértice de grado n−2 en grafo
  k-crítico, KPT; deg 14 dejaría doble-crítico 5);
- garra fija centro 3, hojas 0,1,2; solo orden lex de patrones
  4..14 + orden de grados de hojas (sin orden de grados del resto,
  cf. hueco n=14) + unidades prefijo de la columna del centro;
- clases de color de G−{a,b} (13 vértices) ≤α condicionales a arista,
  toque de colores, simetría de colores por primera aparición,
  vecino común en cada clase (KPT Cor. 3.1);
- vecinos comunes ≥3 todo par (palomar deg≥8 en 13 vértices),
  ≥4 si arista (KPT Cor. 3.1) — en n=14 era ≥4 incondicional;
- A(xy) forma débil (KPT 3.7/3.8); α(N(v))≤deg(v)−5 (KPT 3.10,
  t=4,5,6); m≤84 (Turán T(15,4));
- 5-coloraciones auxiliares de G−v, clases ≤α, v toca los 5 colores;
- conjunto independiente de tamaño exactamente α por posiciones
  (caso α exacto: α≤α codificado + independiente de tamaño α).
Rango α: α≥3 (BKPS α=2 resuelto; de hecho α≥4 por palomar: una
arista deja 13 vértices 4-coloreables con clases ≤α) y α≤7 por δ≥8.
Teóricamente α=6,7 también imposibles (análisis I/H con el lema
C(xy) sin aislados derivado de KPT Cor. 3.1), pero se certificaron
igualmente por SAT. Casos por deg(3)∈{8,9,10,11,12} (centro de la
garra; δ≥8 y deg≤12 cubren todo vértice).
Resultados (Cadical195, iteración 1, 0 cortes, 6–37s por caso):
los 25 casos α∈{3,4,5,6,7} × deg(3)∈{8,9,10,11,12} UNSAT,
CNF 338.611–376.083 cláusulas, pruebas DRAT 186.863–756.263 líneas.
drat-trim **s VERIFIED en los 25** (4,1–31,7s; núcleos
416–15.828 cláusulas), logs `results/n15_alpha*_deg*_drat_trim.log`,
hashes en `results/n15_sha256.txt` (comprobados OK).
Revisión adversarial independiente de codificación/simetría: sin
huecos que invaliden el certificado; compatibilidad de rupturas de
simetría confirmada (el punto que falló en n=14).
Observaciones menores de la auditoría (ninguna invalida): la cita
deg≤12 debe listar el hecho estándar «sin vértice de grado n−2 en
grafo k-crítico» (KPT p.8, también derivable de KPT Prop. 3.11) y la
clasificación k≤5 para deg 14, no solo «KPT»; los avisos de drat-trim
sobre borrado de unidades en deg(3)=12 no afectan al s VERIFIED.
**Conclusión: no existe G doble-crítico χ=6, ω≤4, con n=15**, módulo
condiciones necesarias externas citadas (ω≤4 KPT, deg≤12 como arriba,
δ≥8 Lui, garra Huang–Yu, α≥3 BKPS, props. KPT de las cláusulas
extra). Pasar a «no hay contraejemplo de Tihany (2,5) de orden 15»
requiere además la reducción a subgrafo inducido doble-crítico y la
exclusión de órdenes ≤14 ya certificada. Siguiente orden: n=16.

## Actualización 2026-12-21 — n=16 CERRADO (UNSAT certificado, 36 casos)
Codificación `solve_n16.py`, generalización de `solve_n15.py` con
constantes re-derivadas: 8≤deg≤13 (δ≥8 Lui; deg≤n−3: sin vértice de
grado n−2 en grafo k-crítico, KPT p.8/Prop. 3.11, y deg 15 universal
dejaría doble-crítico 5 en 15 vértices contra clasificación k≤5);
garra centro 3; solo orden lex de patrones 4..15 + orden de grados de
hojas + unidades prefijo columna del centro; clases de G−{a,b}
(14 vértices) ≤α condicionales, toque y vecino común por clase
(KPT Cor. 3.1); vecinos comunes ≥2 todo par (palomar deg≥8 en 14
restantes si no arista) y ≥4 si arista (KPT Cor. 3.1); A(xy) débil
(KPT 3.7/3.8); α(N(v))≤deg(v)−5 (KPT 3.10, t=4..min(8,α));
m≤96 (Turán T(16,4)); 5-coloraciones auxiliares de G−v;
independiente exacto de tamaño α. Rango α=3..8 (α≥4 de hecho por
palomar: arista deja 14 vértices en 4 clases ≤α; α≤8 por δ≥8),
deg(3)=8..13: 36 casos.
**Hueco cazado en revisión adversarial independiente y reparado
antes de certificar**: la primera versión usaba un solo slack para
el salto vecinos-comunes 2→4, lo que imponía ≥3 en no-aristas
(el palomar solo da ≥2; la cota 2 es sharp incluso con el resto de
cláusulas de grafo, con grafo testigo explícito del revisor).
Reparación: dos slacks. La corrida inválida se detuvo y se borró;
los 36 casos se re-ejecutaron con la codificación reparada
(fragmento verificado: no-arista admite exactamente ≥2, arista ≥4).
Resto de la codificación auditado sin huecos (simetrías compatibles,
slacks de clase, toque/vecino por clase, gv, independiente exacto,
cardinalidades/indicadores, cortes CEGIS).
Resultados (Cadical195, iteración 1, 0 cortes, 5,3–215,1s por caso
en paralelo ×4): los 36 casos α∈{3..8} × deg(3)∈{8..13} UNSAT,
CNF 367.351–667.664 cláusulas, DRAT 76.857–1.473.509 líneas.
drat-trim **s VERIFIED en los 36** (núcleos 200–30.645 cláusulas),
logs `results/n16_alpha*_deg*_drat_trim.log`, hashes en
`results/n16_sha256.txt` (comprobados OK). Scripts `run_n16.sh`,
`run_drat_n16.sh`.
**Conclusión: no existe G doble-crítico χ=6, ω≤4, con n=16**,
módulo condiciones externas citadas (ω≤4, Cor. 3.1, Props. 3.7/3.10
y 6-conexidad KPT; deg≤13 como arriba; δ≥8 Lui; garra Huang–Yu;
α≥3 BKPS). Siguiente orden: n=17 (en curso, `solve_n17.py`:
deg≤14, Turán 108, vecinos comunes ≥1/≥4 con tres slacks, α=3..9,
deg(3)=8..14, 49 casos).

## Actualización 2026-12-21 — n=17 CERRADO (UNSAT certificado, 49 casos)
Codificación `solve_n17.py`, mismo marco con constantes
re-derivadas: 8≤deg≤14 (deg≤n−3 como en n=16); vecinos comunes
≥1 todo par (palomar deg≥8 en 15 restantes) y ≥4 si arista
(KPT Cor. 3.1), con **tres** slacks para el salto 1→4 (la lección
del hueco n=16: slacks = 4 − cota de palomar); m≤108
(Turán T(17,4)); α(N(v))≤deg(v)−5 con t=4..min(9,α); α=3..9
(α≥4 de hecho por palomar, α≤9 por δ≥8), deg(3)=8..14: 49 casos.
Revisión adversarial independiente del diff n=16→n=17: sin huecos
(fragmento de vecinos comunes verificado exhaustivamente en
conteos 0..6: SAT ⟺ arista∧≥4 o no-arista∧≥1).
Resultados (Cadical195, iteración 1, 0 cortes CEGIS, 4,1–1602,9s
por caso en paralelo ×4; una interrupción del servicio a mitad de
corrida obligó a relanzar, saltando casos ya UNSAT): los 49 casos
α∈{3..9} × deg(3)∈{8..14} UNSAT, CNF 462.426–1.233.560
cláusulas, DRAT 161.774–3.782.309 líneas. drat-trim **s VERIFIED
en los 49** (núcleos 207–53.750 cláusulas), logs
`results/n17_alpha*_deg*_drat_trim.log`, hashes en
`results/n17_sha256.txt` (comprobados OK). Scripts `run_n17.sh`,
`run_drat_n17.sh`.
**Conclusión: no existe G doble-crítico χ=6, ω≤4, con n=17**,
módulo las mismas condiciones externas citadas que n=14/15/16.
Combinado con n≤13 (literatura/censo) y n=14,15,16 certificados
aquí: ningún contraejemplo de Tihany (2,5) de orden ≤17, módulo
la reducción a subgrafo inducido doble-crítico. Siguiente orden
n=18: constantes análogas (deg≤15, Turán T(18,4)=121, vecinos
comunes ≥0/≥4 con cuatro slacks, α=3..10, deg(3)=8..15, 64 casos);
el coste por caso creció ~×5 de n=16 a n=17 en los casos duros
(α=5..8, deg 10–12), así que n=18 probablemente exige horas y
quizá cláusulas extra o división de casos.

## Actualización 2026-12-21 — n=18 EN CURSO (estado reanudable)
Codificación `solve_n18.py` (generalización de `solve_n17.py`):
8≤deg≤15, Turán T(18,4)=121, vecinos comunes ≥0 todo par (sin
cláusula de palomar: deg≥8 en 16 restantes) y ≥4 si arista
(KPT Cor. 3.1) con **cuatro** slacks, α(N(v)) t=4..min(10,α),
α=3..10 × deg(3)=8..15: 64 casos.
Revisión adversarial independiente ANTES de certificar
(`audit_n18.py`, ALL OK): diff exacto sin cambios ocultos;
fragmento vecinos comunes exhaustivo en conteos 0..6 (29.806
conjuntos de supuestos: SAT ⟺ arista∧≥4 o no-arista∧≥0, sin
repetir el hueco n=16); ind[15] existe; prefijo centro, slacks
de clase (16−α), gv, cobertura 64 casos y compatibilidad de
simetrías verificados. Sin huecos, módulo condiciones externas
citadas en n=14..17.
Corrida `run_n18.sh` (paralelo ×4, orden duros primero, salta
casos ya UNSAT; `run_n18_batch.sh` para lotes reanudables,
`run_drat_n18.sh` para drat-trim con caché). Una interrupción
del servicio mató la primera corrida a los ~16 min; relanzada.
Primer caso: α=8, deg(3)=9 UNSAT (786s, antes de la
interrupción; DRAT pendiente de verificar). Kissat
(`--preprocess=0 --congruence=0`) en α=8, deg(3)=11: UNKNOWN
tras 900s de proceso, no mejor que Cadical195; se sigue con
Cadical. Coste: cláusulas base 0,58M (α=3) a 2,43M (α=10),
α=8 ≈1,70M; ~1 GB RAM por solver y CPU compartida con
throttling, así que los 64 casos son cuestión de horas.
Estado por caso en `results/n18_alpha*_deg*.{json,log}`,
progreso en `results/n18_run.log`.

## Actualización 2026-12-21 — δ≥7 (sin Lui): n=14,15,16,17 CERRADOS (UNSAT certificado, 153 casos)

Re-ejecución completa sin asumir δ≥8 (Lui 2008, informe USRA no
publicado): solo δ≥7=k+1 (KPT). Codificación unificada nueva
`solve_deg7.py` (archivos δ≥8 intactos), auditoría adversarial previa
`audit_deg7.py` (ALL OK, `results/deg7/audit_deg7.log`): fragmentos de
vecinos comunes exhaustivos por n, slacks de clase, DP de indicadores
de grado, orden lex de patrones, compatibilidad de simetrías
constructiva (3000 grafos con garra), cláusulas Prop. 3.10 t=3 y
t=α verbatim en builds reales, aritmética de constantes y cobertura
de los 153 casos.

Cambios exactos respecto a las codificaciones δ≥8 (cada cláusula
revisada; el resto no depende de δ≥8):
- grado inferior 7 en todo vértice (superior n−3 igual);
- casos deg(centro de la garra)=7..n−3;
- α≤n−7 (antes n−8) y α≥3 (n=14) / α≥4 (n=15,16,17) por palomar
  (arista deja n−2 vértices 4-coloreables con clases ≤α):
  n=14 α=3..7×deg3=7..11 (25), n=15 α=4..8×7..12 (30),
  n=16 α=4..9×7..13 (42), n=17 α=4..10×7..14 (56); α exacto en
  cada caso (α≤α + independiente de tamaño α), sin apoyarse en
  α menores ya certificados;
- vecinos comunes: palomar con δ≥7 da ≥2 (n=14), ≥1 (n=15),
  ≥0 (n=16,17) en no-aristas, y ≥4 si arista (KPT Cor. 3.1),
  con 4−palomar slacks (2,3,4,4);
- KPT Prop. 3.10 α(N(v))≤deg(v)−5 con rango t ampliado hacia
  abajo: t=3..α (deg(v)=7 ⇒ α(N(v))≤2; con δ≥8 bastaba t≥4) y
  sin truncar arriba en n−8;
- sin cambio: sin K5 (ω≤4), garra fija, coloraciones
  doble-críticas por par con clases ≤α, toque de colores y vecino
  común por clase (Cor. 3.1), simetría de colores por primera
  aparición, solo orden lex de patrones 4..n−1 + orden de grados
  de hojas (sin orden de grados del resto), prefijo de la columna
  del centro, A(xy) forma débil (KPT 3.7/3.8), m≤T(n,4)=73/84/96/108,
  5-coloraciones auxiliares de G−v con toque, independiente exacto,
  cortes CEGIS (no hicieron falta: UNSAT en iteración 1 en los
  153 casos, 0 cortes).

Resultados (Cadical195, DRAT + CNF exportados en
`results/deg7/n{n}_alpha{a}_deg{d}.{json,cnf,drat,log}`):
los 153 casos UNSAT en iteración 1 (0 cortes CEGIS, ningún SAT):
- n=14: 25/25, solve 4,9–32,9s por caso (Σ302s pared), CNF
  221.115–264.963 cláusulas, DRAT 76.910–226.380 líneas,
  núcleos drat-trim 55–6.189 cláusulas;
- n=15: 30/30, solve 7,5–141,7s (Σ1.419s), CNF
  293.911–424.387, DRAT 108.446–747.652, núcleos 57–14.919;
- n=16: 42/42, solve 11,4–698,2s (Σ9.862s), CNF
  383.684–735.257, DRAT 136.033–1.574.949, núcleos 59–29.430;
- n=17: 56/56, solve 20,3–2.549,0s (Σ38.602s; el más duro
  α=8, deg3=12), CNF 492.228–1.356.454, DRAT
  168.030–3.719.104, núcleos 61–55.954.
Tiempos pared por caso con CPU compartida/throttling y varias
colas en paralelo (también corrían las colas n=18 y otras), así
que son cotas superiores holgadas del coste en solitario.
drat-trim **s VERIFIED en los 153**, logs
`results/deg7/n*_alpha*_deg*_drat_trim.log`, tabla completa con
tiempos/cláusulas/líneas DRAT/núcleos/hashes en
`results/deg7/summary_deg7.md` (+`.json`), hashes sha256 de CNF y
DRAT en `results/deg7_sha256.txt`. Scripts `run_deg7.sh`,
`run_deg7_n17tail.sh`, `run_drat_deg7.sh`, `run_drat_deg7_alpha.sh`,
`retry_deg7.sh`, `summarize_deg7.py`.

Incidencias de la corrida (no afectan al certificado final):
- Cadical195 emitió pruebas DRAT incompletas en 15 casos
  (drat-trim: «ERROR: no conflict»; en modo forward, sin cláusula
  vacía): n=15 α=8 deg3=8,10,11; n=16 α=6 deg3=8,12, α=7 deg3=8,9,10,11,
  α=8 deg3=12, α=9 deg3=9,13; n=17 α=7 deg3=10,11,12. Cada uno se re-resolvió con la misma CNF
  (byte-idéntica, comprobado con cmp) hasta obtener prueba
  verificada (`retry_deg7.sh`; pruebas malas guardadas en
  `results/deg7/retry/*.badproof.drat`). Los tiempos de esos casos
  en la tabla son los del reintento aceptado.
- Casos n=17 α=8 deg3=9,11 y α=10 deg3=9,10,12 murieron OOM en
  algún intento bajo contención de memoria y se re-ejecutaron
  después con éxito; cuatro reinicios del servicio mataron
  las colas en curso (reanudables, saltan casos UNSAT/VERIFIED).
- La cola n=18 (δ≥8) no se tocó en esta re-ejecución: **n=18 con
  δ=7 queda pendiente** (la codificación actual `solve_n18.py`
  asume δ≥8; constantes deg7 serían α=4..11, deg3=7..15,
  palomar ≥0 con 4 slacks, t=3..α en Prop. 3.10).

**Conclusión: δ=7 queda excluido computacionalmente en n≤17** — no
existe G doble-crítico χ=6, ω≤4, con n=14,15,16 ni 17 ni siquiera
permitiendo vértices de grado 7, módulo las condiciones necesarias
externas en régimen δ≥7 citadas arriba (ω≤4, deg≤n−3, Cor. 3.1,
Props. 3.7/3.8/3.10 y 6-conexidad KPT; garra Huang–Yu; δ≥7 KPT).
Esto repara la dependencia de Lui 2008 en los cierres n=14..17:
ya no hace falta δ≥8 para excluir contraejemplos de Tihany (2,5)
de orden ≤17 (combinado con n≤13 de la literatura y la reducción
a subgrafo inducido doble-crítico). No publicado.
