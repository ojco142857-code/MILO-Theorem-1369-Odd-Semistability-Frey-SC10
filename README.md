# Teorema #1369 de MILO — Semiestabilidad Impar de la Curva de Frey–Hellegouarch en `#10 SC`
# MILO Theorem #1369 — Odd Semistability of the Frey–Hellegouarch Curve in `#10 SC`

**Autor / Author:** Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)  
**Identificador Lean 4:** `CuadradosMagicos3x3.Teorema1369.semiestabilidad_impar_Frey_SC10`  
**Fuente interna / Internal source:** `FORMAL_N3/ViaC_FreyModular_y_CierreParidadSC10_8_103.lean` (L417–L502, Sección 8.103)  
**Verificación formal / Formal verification:** Lean `4.36.0` + Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), `EXIT_CODE_PURO = 0`, `EXIT_CODE_VERIFICADO = 0`, `0 sorry`, `0 sorryAx`, sin `native_decide`, solo axiomas estándar (`[propext, Classical.choice, Quot.sound]`).

---

## Español

### Resumen científico
En el problema abierto del cuadrado mágico de cuadrados perfectos $3 \times 3$ en el dominio estrictamente positivo ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, 8 sumas mágicas iguales a $3E$, primitividad), los Niveles 1 y 2 ($E = p^{2a}$ y $E = p^{2a} q^{2b}$) están cerrados incondicionalmente. En el Nivel 3 ($N_3$, $E = p^{2a} q^{2b} r^{2c}$), la rama abierta `#10 SC` ($c = 1$) conduce con exponente $k_p$ impar a la ecuación diofántica:
$$b_2^2 + W^2 = C_0, \qquad W = r^{2c}, \qquad C_0 = p^{k_p + 2 e_p} q^{2b},$$
y a la curva elíptica de Frey–Hellegouarch (modelo de Bennett–Skinner):
$$E_{\mathrm{Frey}} : Y^2 = X^3 + 2 b_2 X^2 + C_0 X,$$
con invariantes de Weierstrass $c_4 = 16(C_0 - 4 W^2)$, $c_6 = 64 b_2 (C_0 + 8 W^2)$, $\Delta = -64 C_0^2 W^2$ y $c_4^3 - c_6^2 = 1728 \Delta$.

El **Teorema `#1369`** (`semiestabilidad_impar_Frey_SC10`) demuestra incondicionalmente que, para todo primo impar $\ell > 2$ con $\neg(\ell \mid p \land \ell \mid r)$ y $\neg(\ell \mid q \land \ell \mid r)$:
1. **Buena reducción fuera de $\{p, q, r\}$:** si $\ell \nmid p, q, r$, entonces $\ell \nmid \Delta = -64 C_0^2 W^2$.
2. **Reducción multiplicativa en $\{p, q, r\}$:** si $(\ell \mid p \lor \ell \mid q)$ con $0 < k_p + 2 e_p$ y $0 < b$, o bien $\ell \mid r$ con $0 < c$, entonces $\ell \nmid c_4 = 16(C_0 - 4 W^2)$.

### Delimitación honesta del alcance
Este paquete certifica de forma incondicional la semiestabilidad en todo primo impar de $E_{\mathrm{Frey}}$, el puente algebraico de Weierstrass, los contraejemplos de necesidad de hipótesis ($\ell = 2$, $p = r = 5$ y $k_p = e_p = 0$) y testigos aritméticos en $(5, 13, 17)$. **No cierra globalmente `#10 SC`, ni el Nivel 3 ($N_3$), ni el problema general $9/9$ con $\omega(E) \ge 4$.**

---

## English

### Scientific Summary
In the open $3 \times 3$ magic square of squares problem in the strictly positive domain ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, 8 magic sums equal to $3E$, primitivity), Levels 1 and 2 ($\omega(E) \le 2$) are unconditionally closed in MILO. At Level 3 ($N_3$, $E = p^{2a} q^{2b} r^{2c}$), the open branch `#10 SC` ($c = 1$) with odd exponent $k_p$ reduces to the Diophantine equation $b_2^2 + W^2 = C_0$ ($W = r^{2c}$, $C_0 = p^{k_p + 2 e_p} q^{2b}$) and its associated Frey–Hellegouarch elliptic curve $E_{\mathrm{Frey}} : Y^2 = X^3 + 2 b_2 X^2 + C_0 X$ with Weierstrass invariants $c_4 = 16(C_0 - 4 W^2)$, $c_6 = 64 b_2 (C_0 + 8 W^2)$, and $\Delta = -64 C_0^2 W^2$.

**Theorem `#1369`** (`semiestabilidad_impar_Frey_SC10`) proves unconditionally that for every odd prime $\ell > 2$ with $\neg(\ell \mid p \land \ell \mid r)$ and $\neg(\ell \mid q \land \ell \mid r)$:
1. **Good reduction outside $\{p, q, r\}$:** $\ell \nmid p, q, r \implies \ell \nmid \Delta$.
2. **Multiplicative (never additive) reduction at $\{p, q, r\}$:** $(\ell \mid p \lor \ell \mid q)$ with $0 < k_p + 2 e_p, 0 < b$, or $\ell \mid r$ with $0 < c \implies \ell \nmid c_4$.

### Honest Scope
This package unconditionally certifies odd semistability of $E_{\mathrm{Frey}}$, the exact Weierstrass bridge, sharpness counterexamples, and arithmetic witnesses in Lean 4.36.0 + Mathlib. **Global closure of `#10 SC`, Level 3 ($N_3$), and the general $9/9$ problem ($\omega(E) \ge 4$) remain open.**

---

## Contenido del paquete (12 archivos / 12 files)
1. `Articulo_Cientifico_Teorema_1369.pdf` y `Articulo_Cientifico_Teorema_1369.tex`
2. `Demostracion_Completa_Teorema_1369.pdf` y `Demostracion_Completa_Teorema_1369.tex`
3. `README.md`
4. `Teorema1369SemiestabilidadFrey.lean` (extracto puro del Teorema `#1369`)
5. `Teorema1369SemiestabilidadFreyVerificado.lean` (puente Weierstrass, necesidad, testigos y Teorema Maestro)
6. `VERIFICACION_FINAL_LEAN.txt` y `verificacion_lean_registro.txt`
7. `lakefile.lean`, `lake-manifest.json` y `lean-toolchain`
