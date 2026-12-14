import Teorema1369SemiestabilidadFrey

/-!
# Teorema #1369 de MILO — Objetivo Lake verificado, puente algebraico y Teorema Maestro
## `semiestabilidad_impar_Frey_SC10` (Sección 8.103)

Complementa el extracto puro `Teorema1369SemiestabilidadFrey.lean` con:
1. `puente_invariantes_Weierstrass_Frey_1369`: derivación exacta de `(c_4, c_6, Δ)` y
   `c_4^3 - c_6^2 = 1728 Δ` para `E_Frey : Y^2 = X^3 + 2 b_2 X^2 + C_0 X` con `b_2^2 + W^2 = C_0`.
2. `necesidad_hipotesis_1369`: contraejemplos aritméticos exactos que prueban la necesidad
   de `2 < ℓ` (reducción aditiva en `ℓ = 2`), de la coprimalidad `¬(ℓ ∣ p ∧ ℓ ∣ r)` (reducción
   aditiva cuando `p = r = 5`) y de la positividad del exponente `0 < kp + 2 ep` (`5 ∣ c_4` en `kp = ep = 0`).
3. `testigos_aritmeticos_Frey_SC10_1369`: testigos concretos en `(p, q, r) = (5, 13, 17)`
   certificando buena reducción en `ℓ ∈ {3, 7, 11, 19}` y reducción multiplicativa en `ℓ ∈ {5, 13, 17}`.
4. `teorema_maestro_1369_semiestabilidad_Frey`: conjunción maestra de todos los resultados.
-/

namespace CuadradosMagicos3x3.Teorema1369

/-- Motor 1 (Puente algebraico): invariantes exactos de Weierstrass `(c_4, c_6, Δ)` de
`E_Frey : Y^2 = X^3 + 2 b_2 X^2 + C_0 X` bajo `b_2^2 + W^2 = C_0`. -/
theorem puente_invariantes_Weierstrass_Frey_1369
    {b2 W C0 : ℤ} (hTerna : b2 ^ 2 + W ^ 2 = C0) :
    let a2 := 2 * b2
    let a4 := C0
    let b2w := 4 * a2
    let b4w := 2 * a4
    let b8w := -a4 ^ 2
    let c4 := b2w ^ 2 - 24 * b4w
    let c6 := -b2w ^ 3 + 36 * b2w * b4w
    let Delta := -b2w ^ 2 * b8w - 8 * b4w ^ 3
    c4 = 16 * (C0 - 4 * W ^ 2) ∧
    c6 = 64 * b2 * (C0 + 8 * W ^ 2) ∧
    Delta = -64 * C0 ^ 2 * W ^ 2 ∧
    c4 ^ 3 - c6 ^ 2 = 1728 * Delta := by
  have hb2_sq : b2 ^ 2 = C0 - W ^ 2 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (4 * (2 * b2)) ^ 2 - 24 * (2 * C0) = 64 * b2 ^ 2 - 48 * C0 := by ring
      _ = 64 * (C0 - W ^ 2) - 48 * C0 := by rw [hb2_sq]
      _ = 16 * (C0 - 4 * W ^ 2) := by ring
  · calc -(4 * (2 * b2)) ^ 3 + 36 * (4 * (2 * b2)) * (2 * C0)
        = -512 * b2 * b2 ^ 2 + 576 * b2 * C0 := by ring
      _ = -512 * b2 * (C0 - W ^ 2) + 576 * b2 * C0 := by rw [hb2_sq]
      _ = 64 * b2 * (C0 + 8 * W ^ 2) := by ring
  · calc -(4 * (2 * b2)) ^ 2 * -C0 ^ 2 - 8 * (2 * C0) ^ 3
        = 64 * C0 ^ 2 * (b2 ^ 2 - C0) := by ring
      _ = 64 * C0 ^ 2 * ((C0 - W ^ 2) - C0) := by rw [hb2_sq]
      _ = -64 * C0 ^ 2 * W ^ 2 := by ring
  · ring

/-- Motor 2 (Necesidad de hipótesis):
- Si `ℓ = 2` (falla `2 < ℓ`), `2 ∣ Δ` y `2 ∣ c_4` simultáneamente (reducción aditiva).
- Si `ℓ = p = r = 5` (falla la coprimalidad `¬(ℓ ∣ p ∧ ℓ ∣ r)`), `5 ∣ Δ` y `5 ∣ c_4`.
- Si `kp = ep = 0` (falla `0 < kp + 2 ep`), para `(p, q, r, b, c) = (5, 13, 17, 1, 1)`
  se tiene `5 ∣ p` y sin embargo `5 ∣ c_4 = 16 * (169 - 4 * 289^2)`. -/
theorem necesidad_hipotesis_1369 :
    ((2 : ℤ) ∣ -64 * (845 : ℤ) ^ 2 * 289 ^ 2 ∧ (2 : ℤ) ∣ 16 * ((845 : ℤ) - 4 * 289 ^ 2)) ∧
    ((5 : ℤ) ∣ -64 * ((5 * 13 ^ 2 : ℕ) : ℤ) ^ 2 * ((5 ^ 2 : ℕ) : ℤ) ^ 2 ∧
     (5 : ℤ) ∣ 16 * (((5 * 13 ^ 2 : ℕ) : ℤ) - 4 * ((5 ^ 2 : ℕ) : ℤ) ^ 2)) ∧
    ((5 : ℤ) ∣ 16 * (((5 ^ 0 * 13 ^ 2 : ℕ) : ℤ) - 4 * ((17 ^ 2 : ℕ) : ℤ) ^ 2)) := by
  decide

/-- Motor 3 (Testigos aritméticos certificados en `(p, q, r) = (5, 13, 17)`, `C_0 = 845`, `W = 289`):
- Buena reducción en `ℓ ∈ {3, 7, 11, 19}` (`ℓ ∤ Δ`).
- Reducción multiplicativa en `ℓ ∈ {5, 13, 17}` (`ℓ ∣ Δ` y `ℓ ∤ c_4`). -/
theorem testigos_aritmeticos_Frey_SC10_1369 :
    (¬ ((3 : ℤ) ∣ -64 * (845 : ℤ) ^ 2 * 289 ^ 2)) ∧
    (¬ ((7 : ℤ) ∣ -64 * (845 : ℤ) ^ 2 * 289 ^ 2)) ∧
    (¬ ((11 : ℤ) ∣ -64 * (845 : ℤ) ^ 2 * 289 ^ 2)) ∧
    (¬ ((19 : ℤ) ∣ -64 * (845 : ℤ) ^ 2 * 289 ^ 2)) ∧
    ((5 : ℤ) ∣ -64 * (845 : ℤ) ^ 2 * 289 ^ 2 ∧ ¬ ((5 : ℤ) ∣ 16 * ((845 : ℤ) - 4 * 289 ^ 2))) ∧
    ((13 : ℤ) ∣ -64 * (845 : ℤ) ^ 2 * 289 ^ 2 ∧ ¬ ((13 : ℤ) ∣ 16 * ((845 : ℤ) - 4 * 289 ^ 2))) ∧
    ((17 : ℤ) ∣ -64 * (845 : ℤ) ^ 2 * 289 ^ 2 ∧ ¬ ((17 : ℤ) ∣ 16 * ((845 : ℤ) - 4 * 289 ^ 2))) := by
  decide

/-- Teorema Maestro del paquete `#1369`: une el Teorema `#1369` (`semiestabilidad_impar_Frey_SC10`),
el puente de invariantes de Weierstrass, los contraejemplos de necesidad de hipótesis y los testigos
aritméticos en `(5, 13, 17)`. -/
theorem teorema_maestro_1369_semiestabilidad_Frey :
    (∀ {p q r kp ep b c ℓ : ℕ}, ℓ.Prime → 2 < ℓ → ∀ (hW hC0 : ℕ),
      hW = r ^ (2 * c) → hC0 = p ^ (kp + 2 * ep) * q ^ (2 * b) →
      ¬ (ℓ ∣ p ∧ ℓ ∣ r) → ¬ (ℓ ∣ q ∧ ℓ ∣ r) →
      (¬ (ℓ ∣ p) → ¬ (ℓ ∣ q) → ¬ (ℓ ∣ r) → ¬ ((ℓ : ℤ) ∣ -64 * (hC0 : ℤ) ^ 2 * (hW : ℤ) ^ 2)) ∧
      (((ℓ ∣ p ∨ ℓ ∣ q) ∧ 0 < kp + 2 * ep ∧ 0 < b) ∨ (ℓ ∣ r ∧ 0 < c) →
        ¬ ((ℓ : ℤ) ∣ 16 * ((hC0 : ℤ) - 4 * (hW : ℤ) ^ 2)))) ∧
    (∀ {b2 W C0 : ℤ}, b2 ^ 2 + W ^ 2 = C0 →
      let c4 := (4 * (2 * b2)) ^ 2 - 24 * (2 * C0)
      let c6 := -(4 * (2 * b2)) ^ 3 + 36 * (4 * (2 * b2)) * (2 * C0)
      let Delta := -(4 * (2 * b2)) ^ 2 * -C0 ^ 2 - 8 * (2 * C0) ^ 3
      c4 = 16 * (C0 - 4 * W ^ 2) ∧ c6 = 64 * b2 * (C0 + 8 * W ^ 2) ∧
      Delta = -64 * C0 ^ 2 * W ^ 2 ∧ c4 ^ 3 - c6 ^ 2 = 1728 * Delta) ∧
    (((2 : ℤ) ∣ -64 * (845 : ℤ) ^ 2 * 289 ^ 2 ∧ (2 : ℤ) ∣ 16 * ((845 : ℤ) - 4 * 289 ^ 2)) ∧
     ((5 : ℤ) ∣ -64 * ((5 * 13 ^ 2 : ℕ) : ℤ) ^ 2 * ((5 ^ 2 : ℕ) : ℤ) ^ 2 ∧
      (5 : ℤ) ∣ 16 * (((5 * 13 ^ 2 : ℕ) : ℤ) - 4 * ((5 ^ 2 : ℕ) : ℤ) ^ 2)) ∧
     ((5 : ℤ) ∣ 16 * (((5 ^ 0 * 13 ^ 2 : ℕ) : ℤ) - 4 * ((17 ^ 2 : ℕ) : ℤ) ^ 2))) ∧
    ((¬ ((3 : ℤ) ∣ -64 * (845 : ℤ) ^ 2 * 289 ^ 2)) ∧
     (¬ ((7 : ℤ) ∣ -64 * (845 : ℤ) ^ 2 * 289 ^ 2)) ∧
     (¬ ((11 : ℤ) ∣ -64 * (845 : ℤ) ^ 2 * 289 ^ 2)) ∧
     (¬ ((19 : ℤ) ∣ -64 * (845 : ℤ) ^ 2 * 289 ^ 2)) ∧
     ((5 : ℤ) ∣ -64 * (845 : ℤ) ^ 2 * 289 ^ 2 ∧ ¬ ((5 : ℤ) ∣ 16 * ((845 : ℤ) - 4 * 289 ^ 2))) ∧
     ((13 : ℤ) ∣ -64 * (845 : ℤ) ^ 2 * 289 ^ 2 ∧ ¬ ((13 : ℤ) ∣ 16 * ((845 : ℤ) - 4 * 289 ^ 2))) ∧
     ((17 : ℤ) ∣ -64 * (845 : ℤ) ^ 2 * 289 ^ 2 ∧ ¬ ((17 : ℤ) ∣ 16 * ((845 : ℤ) - 4 * 289 ^ 2)))) := by
  exact ⟨fun hℓ hℓ_imp hW hC0 hWd hC0d hpr hqr =>
           semiestabilidad_impar_Frey_SC10 hℓ hℓ_imp hW hC0 hWd hC0d hpr hqr,
         fun h => puente_invariantes_Weierstrass_Frey_1369 h,
         necesidad_hipotesis_1369,
         testigos_aritmeticos_Frey_SC10_1369⟩

#print axioms puente_invariantes_Weierstrass_Frey_1369
#print axioms necesidad_hipotesis_1369
#print axioms testigos_aritmeticos_Frey_SC10_1369
#print axioms teorema_maestro_1369_semiestabilidad_Frey

end CuadradosMagicos3x3.Teorema1369
