import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Teorema #1369 del Índice Maestro de MILO — Extracto puro
## `semiestabilidad_impar_Frey_SC10` (Sección 8.103)

Semiestabilidad en todo primo impar `ℓ > 2` de la curva de Frey–Hellegouarch
`E_Frey : Y^2 = X^3 + 2 b_2 X^2 + C_0 X` asociada a `b_2^2 + W^2 = C_0` en la rama
`#10 SC` (`c = 1`, Nivel 3) con `W = r^(2 c)` y `C_0 = p^(kp + 2 ep) q^(2 b)`:
1. **Buena reducción fuera de `{p, q, r}`:** si `ℓ ∤ p`, `ℓ ∤ q` y `ℓ ∤ r`, entonces
   `ℓ ∤ Δ = -64 C_0^2 W^2`.
2. **Reducción multiplicativa en `{p, q, r}`:** si `(ℓ ∣ p ∨ ℓ ∣ q)` con `0 < kp + 2 ep`
   y `0 < b`, o bien `ℓ ∣ r` con `0 < c`, entonces `ℓ ∤ c_4 = 16 (C_0 - 4 W^2)`.

Fuente interna: `FORMAL_N3/ViaC_FreyModular_y_CierreParidadSC10_8_103.lean` (L417–L502).
Autor: Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia).
Verificación formal: Lean 4.36.0 + Mathlib, `0 sorry`, `0 sorryAx`, sin `native_decide`.
-/

namespace CuadradosMagicos3x3.Teorema1369

private lemma nat_prime_dvd_of_dvd_pow {ℓ r n : ℕ} (hℓ : ℓ.Prime) (hd : ℓ ∣ r ^ n) : ℓ ∣ r := by
  induction n with
  | zero =>
    have h1 : ℓ = 1 := Nat.dvd_one.mp (by simpa using hd)
    exact absurd h1 hℓ.ne_one
  | succ k ih =>
    have hmul : ℓ ∣ r ^ k * r := by simpa [pow_succ] using hd
    rcases hℓ.dvd_mul.mp hmul with h1 | h2
    · exact ih h1
    · exact h2

private lemma int_prime_dvd_mul {ℓ : ℕ} {a b : ℤ} (hℓ : ℓ.Prime)
    (hd : (ℓ : ℤ) ∣ a * b) : (ℓ : ℤ) ∣ a ∨ (ℓ : ℤ) ∣ b := by
  have hnat : ℓ ∣ a.natAbs * b.natAbs := by
    rcases hd with ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    rw [← Int.natAbs_mul, hk, Int.natAbs_mul, Int.natAbs_natCast]
  rcases hℓ.dvd_mul.mp hnat with ha | hb
  · left
    rcases ha with ⟨t, ht⟩
    have hzt : (a.natAbs : ℤ) = (ℓ : ℤ) * (t : ℤ) := by rw [ht]; push_cast; ring
    cases Int.natAbs_eq a with
    | inl h => exact ⟨t, by linarith⟩
    | inr h => exact ⟨-(t : ℤ), by linarith⟩
  · right
    rcases hb with ⟨t, ht⟩
    have hzt : (b.natAbs : ℤ) = (ℓ : ℤ) * (t : ℤ) := by rw [ht]; push_cast; ring
    cases Int.natAbs_eq b with
    | inl h => exact ⟨t, by linarith⟩
    | inr h => exact ⟨-(t : ℤ), by linarith⟩

/-- **Teorema #1369 (Sección 8.103) — `semiestabilidad_impar_Frey_SC10`:**
Para todo primo impar `ℓ > 2`, con `hW = r^(2 c)`, `hC0 = p^(kp + 2 ep) q^(2 b)` y
coprimalidad `¬(ℓ ∣ p ∧ ℓ ∣ r)`, `¬(ℓ ∣ q ∧ ℓ ∣ r)`:
- Si `ℓ ∤ p, q, r`, entonces `ℓ ∤ -64 * hC0^2 * hW^2` (buena reducción).
- Si `(ℓ ∣ p ∨ ℓ ∣ q) ∧ 0 < kp + 2 ep ∧ 0 < b`, o bien `ℓ ∣ r ∧ 0 < c`, entonces
  `ℓ ∤ 16 * (hC0 - 4 * hW^2)` (reducción multiplicativa, no aditiva). -/
theorem semiestabilidad_impar_Frey_SC10
    {p q r kp ep b c ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓ_imp : 2 < ℓ)
    (hW : ℕ) (hC0 : ℕ)
    (hW_def : hW = r ^ (2 * c))
    (hC0_def : hC0 = p ^ (kp + 2 * ep) * q ^ (2 * b))
    (hcop_pr : ¬ (ℓ ∣ p ∧ ℓ ∣ r))
    (hcop_qr : ¬ (ℓ ∣ q ∧ ℓ ∣ r)) :
    (¬ (ℓ ∣ p) → ¬ (ℓ ∣ q) → ¬ (ℓ ∣ r) → ¬ ((ℓ : ℤ) ∣ -64 * (hC0 : ℤ) ^ 2 * (hW : ℤ) ^ 2)) ∧
    (((ℓ ∣ p ∨ ℓ ∣ q) ∧ 0 < kp + 2 * ep ∧ 0 < b) ∨ (ℓ ∣ r ∧ 0 < c) →
      ¬ ((ℓ : ℤ) ∣ 16 * ((hC0 : ℤ) - 4 * (hW : ℤ) ^ 2))) := by
  have hℓ_n2 : ¬ (ℓ ∣ 2) := by
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  have hℓ_n64 : ¬ (ℓ ∣ 64) := by
    intro h
    have h64 : (64 : ℕ) = 2 ^ 6 := by decide
    rw [h64] at h
    exact hℓ_n2 (nat_prime_dvd_of_dvd_pow hℓ h)
  have hℓ_n16 : ¬ (ℓ ∣ 16) := by
    intro h
    have h16 : (16 : ℕ) = 2 ^ 4 := by decide
    rw [h16] at h
    exact hℓ_n2 (nat_prime_dvd_of_dvd_pow hℓ h)
  have hℓ_n4 : ¬ (ℓ ∣ 4) := by
    intro h
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4] at h
    exact hℓ_n2 (nat_prime_dvd_of_dvd_pow hℓ h)
  refine ⟨?_, ?_⟩
  · intro hnp hnq hnr hd
    have hd_nat : ℓ ∣ 64 * hC0 ^ 2 * hW ^ 2 := by
      have hneg : (ℓ : ℤ) ∣ ((64 * hC0 ^ 2 * hW ^ 2 : ℕ) : ℤ) := by
        rcases hd with ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        push_cast
        linarith
      exact Int.ofNat_dvd.mp hneg
    rcases hℓ.dvd_mul.mp hd_nat with h1 | hW2
    · rcases hℓ.dvd_mul.mp h1 with h64 | hC2
      · exact hℓ_n64 h64
      · have hC : ℓ ∣ hC0 := nat_prime_dvd_of_dvd_pow hℓ hC2
        rw [hC0_def] at hC
        rcases hℓ.dvd_mul.mp hC with hp' | hq'
        · exact hnp (nat_prime_dvd_of_dvd_pow hℓ hp')
        · exact hnq (nat_prime_dvd_of_dvd_pow hℓ hq')
    · have hWd : ℓ ∣ hW := nat_prime_dvd_of_dvd_pow hℓ hW2
      rw [hW_def] at hWd
      exact hnr (nat_prime_dvd_of_dvd_pow hℓ hWd)
  · intro hcase hd
    rcases int_prime_dvd_mul hℓ hd with h16 | hsub
    · exact hℓ_n16 (Int.ofNat_dvd.mp h16)
    · rcases hcase with ⟨hpq, hkp_pos, hb_pos⟩ | ⟨hrd, hc_pos⟩
      · have hℓ_C0 : (ℓ : ℤ) ∣ (hC0 : ℤ) := by
          apply Int.ofNat_dvd.mpr
          rw [hC0_def]
          rcases hpq with hpd | hqd
          · exact dvd_mul_of_dvd_left (dvd_pow hpd (by omega)) _
          · exact dvd_mul_of_dvd_right (dvd_pow hqd (by omega)) _
        have hℓ_4W2 : (ℓ : ℤ) ∣ 4 * (hW : ℤ) ^ 2 := by
          rcases hℓ_C0 with ⟨k1, hk1⟩
          rcases hsub with ⟨k2, hk2⟩
          exact ⟨k1 - k2, by linarith⟩
        have h4W2_nat : ℓ ∣ 4 * hW ^ 2 := Int.ofNat_dvd.mp (by push_cast; exact hℓ_4W2)
        rcases hℓ.dvd_mul.mp h4W2_nat with h4 | hW2
        · exact hℓ_n4 h4
        · have hWd : ℓ ∣ hW := nat_prime_dvd_of_dvd_pow hℓ hW2
          rw [hW_def] at hWd
          have hrd' : ℓ ∣ r := nat_prime_dvd_of_dvd_pow hℓ hWd
          rcases hpq with hpd | hqd
          · exact hcop_pr ⟨hpd, hrd'⟩
          · exact hcop_qr ⟨hqd, hrd'⟩
      · have hℓ_W : (ℓ : ℤ) ∣ (hW : ℤ) := by
          apply Int.ofNat_dvd.mpr
          rw [hW_def]
          exact dvd_pow hrd (by omega)
        have hℓ_4W2 : (ℓ : ℤ) ∣ 4 * (hW : ℤ) ^ 2 :=
          dvd_mul_of_dvd_right (dvd_pow hℓ_W (by decide)) 4
        have hℓ_C0 : (ℓ : ℤ) ∣ (hC0 : ℤ) := by
          rcases hsub with ⟨k1, hk1⟩
          rcases hℓ_4W2 with ⟨k2, hk2⟩
          exact ⟨k1 + k2, by linarith⟩
        have hC0_nat : ℓ ∣ hC0 := Int.ofNat_dvd.mp hℓ_C0
        rw [hC0_def] at hC0_nat
        rcases hℓ.dvd_mul.mp hC0_nat with hp' | hq'
        · exact hcop_pr ⟨nat_prime_dvd_of_dvd_pow hℓ hp', hrd⟩
        · exact hcop_qr ⟨nat_prime_dvd_of_dvd_pow hℓ hq', hrd⟩

#print axioms semiestabilidad_impar_Frey_SC10

end CuadradosMagicos3x3.Teorema1369
