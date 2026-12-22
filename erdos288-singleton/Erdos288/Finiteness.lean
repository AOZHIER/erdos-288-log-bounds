import Erdos288.SingletonLinearFormCore

namespace Erdos288.SingletonForm

open Filter

def Solutions : Set (ℕ × ℕ × ℕ) :=
  {t | t.1 < t.2.1 ∧ 1 ≤ t.2.2 ∧ ∃ m : ℤ,
    harmonicRat t.2.1 - harmonicRat t.1 + 1 / (t.2.2 : ℚ) = m}

/-- The witnesses required by (2) and (3) of the paper. -/
def FormAt (b : ℕ) : Prop :=
  let a := b / 7
  let D := (Finset.Icc 1 (3*a)).lcm id
  ∃ (G : ℕ) (Q : ℤ) (P : ℚ) (I : ℝ),
    0 < D ∧ 0 < G ∧ I = Q * (harmonicRat b : ℝ) - P ∧
    (G : ℤ) ∣ Q ∧ (∃ d : ℤ, (D : ℚ) * P = G * (d : ℚ)) ∧
    Real.exp (-(34/100 : ℝ) * a) < I ∧ I < Real.exp (-(32/100 : ℝ) * a) ∧
    |(Q : ℝ)| < Real.exp (655/100 * a) ∧ 270/100 * a < Real.log G ∧
    Real.log D < 301/100 * a

theorem separation_of_form {b x : ℕ} (hb : 490 ≤ b) (hf : FormAt b)
    (hx : x < b) (m : ℤ) :
    Real.exp (-(99/100 : ℝ) * b) <
      |(harmonicRat b : ℝ) - (harmonicRat x : ℝ) - m| := by
  by_cases h : x ≤ 3 * (b / 7)
  · obtain ⟨G,Q,P,I,d,g,e,u,v,l,r,q,s,t⟩ := hf
    exact linear_form_contradiction_small_x (a := b / 7) (by omega) (by omega)
      d g e u v (lcm_mul_harmonicRat_isInt h) l r q s t
  · exact (large_x_distance_bound (a := b / 7) (by omega) (by omega) hx (by omega)).2.2 m

/-- Each pair (x,b) determines c, even when c lies inside the interval. -/
theorem finite_bounded (B : ℕ) :
    {t ∈ Solutions | t.2.1 ≤ B}.Finite := by
  let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun u =>
    (u.1, u.2, (harmonicRat u.2 - harmonicRat u.1).den)
  refine (((Finset.range (B+1) ×ˢ Finset.range (B+1)).finite_toSet).image f).subset ?_
  rintro ⟨x,b,c⟩ ⟨⟨hx,hc,m,he⟩,hb⟩
  change x < b at hx
  change b ≤ B at hb
  refine ⟨(x,b), ?_, ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · exact congrArg (fun d => (x,b,d)) (singleton_reduced_denom_eq_c hc he)

private theorem harmonic_strict : StrictMono harmonicRat := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [harmonicRat_succ]
  exact lt_add_of_pos_right _ (by positivity)

def cutoff : ℕ :=
  ∑ k ∈ Finset.range 201, ∑ l ∈ Finset.range 201, (harmonicRat k - harmonicRat l).num.natAbs

private theorem avoids {p k l : ℕ} (h : cutoff < p) (hl : l < k) (hk : k ≤ 200) :
    ¬ p ∣ (harmonicRat k - harmonicRat l).num.natAbs := by
  have ne : (harmonicRat k - harmonicRat l).num ≠ 0 := by
    simpa using (sub_pos.mpr (harmonic_strict hl)).ne'
  intro hd
  apply h.not_ge
  apply le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) hd)
  unfold cutoff
  exact le_trans (Finset.single_le_sum (f := fun j => (harmonicRat k - harmonicRat j).num.natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show l < 201 by omega)))
    (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range 201, (harmonicRat i - harmonicRat j).num.natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show k < 201 by omega)))

private lemma away_sum {p : ℕ} (hp : p.Prime) : ∀ s : Finset ℕ, (∀ t ∈ s, ¬ p ∣ t) →
      ¬ p ∣ (∑ t ∈ s, (1 : ℚ) / (t : ℚ)).den := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp [hp.not_dvd_one]
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha]
      intro hdvd
      have hmul := dvd_trans hdvd (Rat.add_den_dvd _ _)
      rcases hp.dvd_mul.mp hmul with h1 | h2
      · have hden_a : ((1 : ℚ) / (a : ℚ)).den ∣ a := by
          have hq : (1 : ℚ) / (a : ℚ) = Rat.divInt 1 a := by rw [Rat.divInt_eq_div]; rfl
          rw [hq]
          exact Int.ofNat_dvd.mp (Rat.den_dvd 1 a)
        exact hs a (Finset.mem_insert_self a s') (dvd_trans h1 hden_a)
      · exact ih (fun t ht => hs t (Finset.mem_insert_of_mem ht)) h2

private def Good (q : ℚ) : Prop := ¬ 2 ∣ q.den

private lemma Good.sub {a b : ℚ} (ha : Good a) (hb : Good b) : Good (a-b) :=
  fun h => (Nat.prime_two.dvd_mul.mp (dvd_trans h (Rat.sub_den_dvd a b))).elim ha hb

private lemma Good.scale {a : ℚ} (ha : Good a) (n : ℕ) : Good (n*a) := by
  intro h
  have hd := Nat.prime_two.dvd_mul.mp (dvd_trans h (Rat.mul_den_dvd (n:ℚ) a))
  exact ha (hd.resolve_left (by simp))

private lemma halve (x b : ℕ) :
    Good ((harmonicRat b - harmonicRat x) - (harmonicRat (b/2) - harmonicRat (x/2))/2) := by
  let S := fun (n : ℕ) => ∑ t ∈ (Finset.Icc 1 n).filter (fun t => ¬ 2 ∣ t), (1 : ℚ) / t
  have hn (n : ℕ) : Good (S n) :=
    away_sum Nat.prime_two _ (fun _ h => (Finset.mem_filter.mp h).2)
  have e (n : ℕ) : (2:ℚ) * harmonicRat n = harmonicRat (n/2) + 2 * S n := by
    simpa [S] using (prime_mul_harmonicRat_split (n := n) Nat.prime_two)
  convert (hn b).sub (hn x) using 1
  linarith [e b, e x]

private lemma half_even {b x c : ℕ} (hx : x < b)
    (h : Good (c * (harmonicRat b - harmonicRat x) / 2)) : 2 ∣ c := by
  induction b using Nat.strong_induction_on generalizing x with
  | ind b ih =>
    by_cases lt : x/2 < b/2
    · apply ih (b/2) (by omega) lt
      convert (h.scale 2).sub ((halve x b).scale c) using 1
      push_cast
      ring
    · have e : b = x+1 := by omega
      rw [e, harmonicRat_succ] at h
      have g : Good ((c:ℚ)/2) := by
        convert h.scale (x+1) using 1
        push_cast
        field_simp
        ring
      let r := (c:ℚ)/2
      have cr : (c:ℤ) * r.den = 2 * r.num := by
        have he : (c:ℚ) / 2 = (r.num:ℚ) / r.den := (Rat.num_div_den r).symm
        have z := (div_eq_div_iff (by norm_num) (by positivity)).mp he
        rw [mul_comm (r.num:ℚ)] at z
        exact_mod_cast z
      have d : 2 ∣ c * r.den := by
        apply Int.ofNat_dvd.mp
        push_cast
        exact ⟨r.num,cr⟩
      exact (Nat.prime_two.dvd_mul.mp d).resolve_right g

private lemma length_bound {b x c : ℕ} (hx : x < b) (hc : 1 ≤ c)
    (h : Good (c * (harmonicRat b - harmonicRat x))) : b - x < 2*c := by
  induction b using Nat.strong_induction_on generalizing x c with
  | ind b ih =>
    by_cases lt : x/2 < b/2
    · have g : Good (c * (harmonicRat (b/2) - harmonicRat (x/2)) / 2) := by
        convert h.sub ((halve x b).scale c) using 1
        ring
      obtain ⟨d,hd⟩ := half_even lt g
      rw [hd] at g
      push_cast at g
      have gd : Good (d * (harmonicRat (b/2) - harmonicRat (x/2))) := by
        convert g using 1
        ring
      have := ih (b/2) (by omega) lt (by omega : 1 ≤ d) gd
      omega
    · omega

/-- A dyadic obstruction, independent of any prime asymptotic. -/
theorem singleton_length_bound {b x c : ℕ} {m : ℤ} (hx : x < b) (hc : 1 ≤ c)
    (he : harmonicRat b - harmonicRat x + 1 / (c : ℚ) = m) : b - x < 2*c := by
  apply length_bound hx hc
  rw [show (c:ℚ) * (harmonicRat b - harmonicRat x) = ((c:ℤ) * m - 1 : ℤ) by
    push_cast
    field_simp at he
    linarith]
  unfold Good
  rw [Rat.den_intCast]
  decide

theorem band_prime_dvd {b x p : ℕ} (hx : x ≤ 3 * (b / 7)) (hp : p.Prime)
    (ht : cutoff < p) (hl : b < 200*p) (hu : p ≤ b) :
    p ∣ (harmonicRat b - harmonicRat x).den := by
  let S := fun (n : ℕ) => ∑ t ∈ (Finset.Icc 1 n).filter (fun t => ¬ p ∣ t), (1 : ℚ) / t
  let q := harmonicRat b - harmonicRat x
  let r := harmonicRat (b/p) - harmonicRat (x/p)
  let z := q - (S b - S x)
  have eq : r = (p : ℚ) * z := by
    have e : (p : ℚ) * harmonicRat b = harmonicRat (b/p) + p * S b :=
      prime_mul_harmonicRat_split hp
    have f : (p : ℚ) * harmonicRat x = harmonicRat (x/p) + p * S x :=
      prime_mul_harmonicRat_split hp
    unfold z q r
    linarith
  have cross : r.num * (z.den : ℤ) = (p : ℤ) * z.num * r.den := by
    have e : (r.num : ℚ) / r.den = (p : ℚ) * ((z.num : ℚ) / z.den) := by
      rw [Rat.num_div_den, Rat.num_div_den, eq]
    rw [← mul_div_assoc] at e
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp e
  have hd : (p : ℤ) ∣ r.num * z.den := by rw [cross]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hd' : p ∣ r.num.natAbs * z.den := by
    simpa [Int.natAbs_mul] using (Int.natCast_dvd.mp hd)
  have hz : p ∣ z.den := (hp.dvd_mul.mp hd').resolve_left
    (avoids ht (floor_div_lt_of_small_x hx hp.pos hu)
      (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hp.pos).mpr hl)))
  have hn (n : ℕ) : ¬ p ∣ (S n).den := away_sum hp _ (fun _ h => (Finset.mem_filter.mp h).2)
  refine (hp.dvd_mul.mp (dvd_trans hz (Rat.sub_den_dvd q (S b - S x)))).resolve_right ?_
  intro h
  exact (hp.dvd_mul.mp (dvd_trans h (Rat.sub_den_dvd (S b) (S x)))).elim (hn b) (hn x)

/-- A sufficient prime distribution estimate, separated from the form construction. -/
def PrimeSupply (b : ℕ) : Prop :=
  Real.exp (99/100 * (b : ℝ)) <
    ((∏ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ b < 200*p), p : ℕ) : ℝ)

theorem no_large_start {b x c : ℕ} {m : ℤ} (hb : 490 ≤ b) (hx : x < b)
    (h : 3 * (b / 7) < x) (hc : 1 ≤ c)
    (he : harmonicRat b - harmonicRat x + 1 / (c : ℚ) = m) : False := by
  obtain ⟨l,u,_⟩ := large_x_distance_bound (a := b / 7) (by omega) h hx (by omega)
  have pos : (0 : ℝ) < (harmonicRat b : ℝ) - harmonicRat x := lt_of_lt_of_le (by positivity) l
  have hl := singleton_length_bound hx hc he
  have er := congrArg (fun t : ℚ => (t : ℝ)) he
  push_cast at er
  have smallC : c < 10 := by
    by_contra! hn
    have le : (1:ℝ) / c ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
    have a : (0:ℤ) < m := by
      exact_mod_cast (show (0:ℝ) < m by linarith [show (0:ℝ) < 1/c by positivity])
    have d : m < 1 := by exact_mod_cast (show (m:ℝ) < 1 by linarith)
    omega
  have hx1 : 1 ≤ x := by omega
  have xp : (0 : ℝ) < x := by positivity
  have rat : (b : ℝ) / x < 3 / 2 := by
    rw [div_lt_div_iff₀ xp (by norm_num)]
    exact_mod_cast (show b * 2 < 3 * x by omega)
  have small : (harmonicRat b : ℝ) - harmonicRat x < 1/2 :=
    lt_of_le_of_lt (harmonicReal_diff_le_log hx1 hx.le)
      (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < (b:ℝ)/x by positivity)])
  by_cases one : c = 1
  · subst c
    norm_num at er
    have a : (1:ℤ) < m := by exact_mod_cast (show (1:ℝ) < m by linarith)
    have d : m < 2 := by exact_mod_cast (show (m:ℝ) < 2 by linarith)
    omega
  · have le : (1:ℝ) / c ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ c by omega))
    have a : (0:ℤ) < m := by
      exact_mod_cast (show (0:ℝ) < m by linarith [show (0:ℝ) < 1/c by positivity])
    have d : m < 1 := by exact_mod_cast (show (m:ℝ) < 1 by linarith)
    omega

/-- Unconditional finiteness in the large-start region, with b < 490. -/
theorem large_start_finite :
    {t ∈ Solutions | 3 * (t.2.1 / 7) < t.1}.Finite := by
  refine (finite_bounded 489).subset ?_
  rintro ⟨x,b,c⟩ ⟨sol,h⟩
  refine ⟨sol, ?_⟩
  change b ≤ 489
  by_contra! hb
  obtain ⟨hx,hc,m,he⟩ := sol
  exact no_large_start (by omega : 490 ≤ b) hx h hc he

theorem no_solution_of_inputs {b x c : ℕ} {m : ℤ} (hb : 490 ≤ b)
    (ht : 200 * cutoff ≤ b) (hf : FormAt b) (hp : PrimeSupply b)
    (hx : x < b) (hc : 1 ≤ c)
    (he : harmonicRat b - harmonicRat x + 1 / (c : ℚ) = m) : False := by
  by_cases h : x ≤ 3 * (b / 7)
  · let s := (Finset.Icc 1 b).filter (fun p => p.Prime ∧ b < 200*p)
    have hd : (∏ p ∈ s, p) ∣ c := by
      apply Finset.prod_primes_dvd
      · exact fun p hmem => (Finset.mem_filter.mp hmem).2.1.prime
      intro p hmem
      obtain ⟨hi,pr,lt⟩ := Finset.mem_filter.mp hmem
      rw [← singleton_reduced_denom_eq_c hc he]
      exact band_prime_dvd h pr (by omega) lt (Finset.mem_Icc.mp hi).2
    have big : Real.exp (99/100 * (b:ℝ)) < c :=
      lt_of_lt_of_le hp (by exact_mod_cast Nat.le_of_dvd hc hd)
    have sep := separation_of_form hb hf hx m
    have er := congrArg (fun t : ℚ => (t : ℝ)) he
    push_cast at er
    rw [show (harmonicRat b : ℝ) - harmonicRat x - m = -(1/(c:ℝ)) by linarith,
      abs_neg, abs_of_pos (by positivity), neg_mul, Real.exp_neg, ← one_div] at sep
    exact (one_div_lt_one_div_of_lt (Real.exp_pos _) big).asymm sep
  · exact no_large_start hb hx (by omega) hc he

theorem singleton_finite_of_inputs
    (forms : ∀ᶠ b in atTop, FormAt b)
    (primes : ∀ᶠ b in atTop, PrimeSupply b) : Solutions.Finite := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (forms.and primes)
  refine (finite_bounded (max B (max 490 (200 * cutoff)))).subset ?_
  rintro ⟨x,b,c⟩ sol
  refine ⟨sol, ?_⟩
  change b ≤ _
  by_contra! high
  obtain ⟨hx,hc,m,he⟩ := sol
  obtain ⟨hf,hp⟩ := hB b (by omega)
  exact no_solution_of_inputs (by omega) (by omega) hf hp hx hc he

def primeProduct (b : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 b).filter Nat.Prime, p

/-- A fixed-precision consequence of the prime number theorem. -/
def PrimeEstimate : Prop :=
  ∀ᶠ n : ℕ in atTop, Real.exp (999/1000 * (n : ℝ)) < primeProduct n ∧
    (primeProduct n : ℝ) < Real.exp (1001/1000 * (n : ℝ))

private theorem split_product {k b : ℕ} (h : k ≤ b) :
    primeProduct b = primeProduct k *
      ∏ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ k < p), p := by
  unfold primeProduct
  rw [← Finset.prod_filter_mul_prod_filter_not _ (fun p => p ≤ k)]
  congr 1
  · apply Finset.prod_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨⟨l,_⟩,pr⟩,u⟩ => ⟨⟨l,u⟩,pr⟩,
      fun ⟨⟨l,u⟩,pr⟩ => ⟨⟨⟨l,u.trans h⟩,pr⟩,u⟩⟩
  · simp only [Finset.filter_filter, not_le]

private theorem product_gap {k b : ℕ} {t : ℝ} (h : k ≤ b)
    (lo : Real.exp (999/1000 * (b : ℝ)) < primeProduct b)
    (hi : (primeProduct k : ℝ) < Real.exp (1001/1000 * (k : ℝ)))
    (gap : 1001/1000 * (k : ℝ) + t ≤ 999/1000 * (b : ℝ)) :
    Real.exp t < ((∏ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ k < p), p : ℕ) : ℝ) := by
  rw [split_product h, Nat.cast_mul] at lo
  by_contra! bad
  exact lo.not_ge ((mul_le_mul hi.le bad (by positivity) (Real.exp_pos _).le).trans
    (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr gap))

theorem primeSupply_of_estimate (est : PrimeEstimate) : ∀ᶠ b in atTop, PrimeSupply b := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 est
  refine eventually_atTop.2 ⟨200*N, fun b hb => ?_⟩
  have low := (hN b (by omega)).1
  have gap := product_gap (k := b/200) (b := b) (t := 99/100 * (b : ℝ)) (by omega) low
    (hN _ (by omega)).2 (by
      have h : 200 * ((b/200 : ℕ) : ℝ) ≤ (b : ℝ) := by
        exact_mod_cast (show 200 * (b/200) ≤ b by omega)
      linarith [(Nat.cast_nonneg (α := ℝ) b)])
  simp_rw [Nat.div_lt_iff_lt_mul (show 0 < 200 by decide), mul_comm _ 200] at gap
  exact gap

/-- Paper Theorem A, conditional on the linear-form construction. -/
theorem eventual_separation_of_forms (forms : ∀ᶠ b in atTop, FormAt b) :
    ∀ᶠ b : ℕ in atTop, ∀ x : ℕ, x < b → ∀ m : ℤ,
      Real.exp (-(99/100 : ℝ) * b) <
        |(harmonicRat b : ℝ) - (harmonicRat x : ℝ) - m| := by
  filter_upwards [forms, eventually_ge_atTop 490] with b hf hb x hx m
  exact separation_of_form hb hf hx m

/-- Paper Corollary B with both remaining inputs explicit. -/
theorem singleton_finite_of_form_and_prime_estimate
    (forms : ∀ᶠ b in atTop, FormAt b) (est : PrimeEstimate) : Solutions.Finite :=
  singleton_finite_of_inputs forms (primeSupply_of_estimate est)

end Erdos288.SingletonForm
