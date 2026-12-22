import Erdos288.Cancellation

namespace Erdos288.SingletonForm
open Finset Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

theorem factor_ne {n : ℕ} (hn : n < p) : (n.factorial : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => hn.not_ge ((hp.out.dvd_factorial).mp h)

theorem low_digit {n : ℕ} {x y : ℤ} (hn : n < p) (h : (x : ZMod p) = y) :
    (zChoose x n : ZMod p) = zChoose y n := by
  apply mul_left_cancel₀ (factor_ne hn)
  rw [← Int.cast_natCast (R := ZMod p), ← Int.cast_mul, ← Int.cast_mul,
    zChoose_mul_factorial, zChoose_mul_factorial]
  simp only [Int.cast_prod, Int.cast_sub,h]

private theorem decomp (n p : ℕ) : n = n/p*p+n%p := by
  rw [mul_comm]; exact (Nat.div_add_mod n p).symm

theorem digit_B (b h y : ℕ) (hy : y < p) :
    (b.choose (h*p+y) : ZMod p) =
      ((b/p).choose h : ZMod p) * ((b%p).choose y : ZMod p) := by
  have t := zChoose_lucas_modP (p := p) (b/p : ℕ) h (b%p) y
    (Nat.mod_lt _ hp.out.pos) hy
  rw [← Nat.cast_mul, ← Nat.cast_add, ← decomp, zChoose_natCast,zChoose_natCast] at t
  simpa only [Int.cast_natCast] using t

theorem digit_A (a h y : ℕ) (hy : y < p) :
    ((h*p+y+a).choose a : ZMod p) =
      ((h+a/p).choose (a/p) : ZMod p) * ((a%p+y).choose (a%p) : ZMod p) := by
  have hu := Nat.mod_lt a hp.out.pos
  have eq : h*p+y+a = (h+a/p)*p+(a%p+y) := by
    rw [add_mul]; have := decomp a p; omega
  by_cases le : a%p+y < p
  · have t := zChoose_lucas_modP (p := p) (↑(h+a/p) : ℤ) (a/p) (a%p+y) (a%p) le hu
    rw [← Nat.cast_mul, ← Nat.cast_add, ← eq, ← decomp, zChoose_natCast,zChoose_natCast] at t
    simpa only [Int.cast_natCast] using t
  · have eq' : h*p+y+a = (h+a/p+1)*p+(a%p+y-p) := by rw [eq,add_mul (h+a/p) 1,one_mul]; omega
    have t := zChoose_lucas_modP (p := p) (↑(h+a/p+1) : ℤ) (a/p) (a%p+y-p) (a%p)
      (by omega) hu
    rw [← Nat.cast_mul, ← Nat.cast_add, ← eq', ← decomp, zChoose_natCast,
      Nat.choose_eq_zero_of_lt (by omega : a%p+y-p < a%p), Nat.cast_zero,
      mul_zero,Int.cast_natCast] at t
    have z := low_digit (p := p) (x := ↑(a%p+y)) (y := ↑(a%p+y-p:ℕ)) hu (by
      rw [Int.cast_natCast,Int.cast_natCast,Nat.cast_sub (by omega),ZMod.natCast_self,sub_zero])
    rw [zChoose_natCast,zChoose_natCast,Int.cast_natCast,Int.cast_natCast,
      Nat.choose_eq_zero_of_lt (by omega : a%p+y-p < a%p), Nat.cast_zero] at z
    rw [t,z,mul_zero]

theorem upper_zero {u y : ℕ} (hu : u < p) (hy : y < p) (h : p-1-u < y) :
    ((u+y).choose u : ZMod p) = 0 := by
  have z := low_digit (p := p) (x := ↑(u+y)) (y := ↑(u+y-p:ℕ)) hu (by
    rw [Int.cast_natCast,Int.cast_natCast,Nat.cast_sub (by omega),ZMod.natCast_self,sub_zero])
  rw [zChoose_natCast,zChoose_natCast,Int.cast_natCast,Int.cast_natCast,
    Nat.choose_eq_zero_of_lt (by omega : u+y-p < u),Nat.cast_zero] at z
  exact z

def lastDigit (b i : ℕ) : ℤ :=
  zChoose ((b:ℤ)-3*(↑(b/7:ℕ):ℤ)-1-i) (b-6*(b/7)-1)

def highDigit (b p h : ℕ) : ℤ := ↑((b-3*(b/7)-1)/p : ℕ) - h

omit hp in
theorem last_eq {b h y : ℕ} (hb : 7 ≤ b) :
    lastDigit b (h*p+y) = zChoose (highDigit b p h * p +
      (↑((b-3*(b/7)-1)%p:ℕ) - (y:ℤ))) (((b-6*(b/7)-1)/p)*p+(b-6*(b/7)-1)%p) := by
  unfold lastDigit highDigit
  rw [← decomp]
  congr 1
  have q := decomp (b-3*(b/7)-1) p
  rw [Nat.cast_add, Nat.cast_mul, sub_mul, ← Nat.cast_mul]
  omega

theorem last_small {b h y : ℕ} (hb : 7 ≤ b)
    (hy : y ≤ (b-3*(b/7)-1)%p) (ht : (b-3*(b/7)-1)%p-y < (b-6*(b/7)-1)%p) :
    (p:ℤ) ∣ lastDigit b (h*p+y) := by
  rw [last_eq hb, ← Nat.cast_sub hy]
  exact (first_order_lucas_lift ht (Nat.mod_lt _ hp.out.pos) _ _).1


def headDigit (b i : ℕ) : ℤ :=
  (-1 : ℤ)^(i+b/7) * (b.choose i : ℤ) * ((i+b/7).choose (b/7) : ℤ)

def headScale (b p h : ℕ) : ℤ :=
  (-1 : ℤ)^(h*p+b/7) * ((b/p).choose h : ℤ) * ((h+(b/7)/p).choose ((b/7)/p) : ℤ)

theorem head_eq {b h y : ℕ} (hy : y < p) :
    (headDigit b (h*p+y) : ZMod p) = (headScale b p h : ZMod p) *
      ((-1 : ZMod p)^y * ((b%p).choose y : ZMod p) *
      (((b/7)%p+y).choose ((b/7)%p) : ZMod p)) := by
  unfold headDigit headScale
  push_cast
  rw [digit_A _ _ _ hy,digit_B _ _ _ hy, show h*p+y+b/7 = h*p+b/7+y by omega, pow_add _ (h*p+b/7)]
  ring

theorem head_vanish {b h y : ℕ} (hy : y < p)
    (hz : b%p < y ∨ p-1-(b/7)%p < y) : (p:ℤ) ∣ headDigit b (h*p+y) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, head_eq hy]
  rcases hz with hz | hz
  · simp [Nat.choose_eq_zero_of_lt hz]
  · rw [upper_zero (Nat.mod_lt _ hp.out.pos) hy hz,mul_zero,mul_zero]

theorem head_double {b h y : ℕ} (hy : y < p)
    (hv : b%p < y) (hu : p-1-(b/7)%p < y) : (p:ℤ)^2 ∣ headDigit b (h*p+y) := by
  unfold headDigit
  rw [sq]
  apply mul_dvd_mul
  · apply dvd_mul_of_dvd_right
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_natCast,digit_B _ _ _ hy,
      Nat.choose_eq_zero_of_lt hv,Nat.cast_zero,mul_zero]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_natCast,digit_A _ _ _ hy,
      upper_zero (Nat.mod_lt _ hp.out.pos) hy hu,mul_zero]

end Erdos288.SingletonForm
