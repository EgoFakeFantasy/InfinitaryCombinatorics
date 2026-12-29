import Formalizations.KatetovMaximalMADSplitting.Algebra
import Mathlib.Algebra.Group.Submonoid.Defs

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set

/-- Increasing representatives, identifying finite changes. Every cofinite-domain
increasing injection eventually above the diagonal admits such a representative. -/
def IncreasingMap := { f : ℕ → ℕ // StrictMono f }

instance increasingSetoid : Setoid IncreasingMap where
  r f g := TailEq f.val g.val
  iseqv := ⟨fun f => by simp [TailEq], fun {_ _} h => TailEq.symm h,
    fun {_ _ _} h i => TailEq.trans h i⟩

def MapClass := Quotient increasingSetoid

private def incId : IncreasingMap := ⟨id, strictMono_id⟩
private def incComp (f g : IncreasingMap) : IncreasingMap :=
  ⟨f.val ∘ g.val, f.property.comp g.property⟩

private theorem incComp_congr {f f' g g' : IncreasingMap}
    (hf : f ≈ f') (hg : g ≈ g') : incComp f g ≈ incComp f' g' := by
  change TailEq (f.val ∘ g.val) (f'.val ∘ g'.val)
  exact TailEq.trans (TailEq.comp_right (show TailEq f.val f'.val from hf) g.property.injective)
    (TailEq.comp_left (show TailEq g.val g'.val from hg) f'.val)

instance : One MapClass := ⟨⟦incId⟧⟩
instance : Mul MapClass := ⟨Quotient.map₂ incComp (fun _ _ hf _ _ hg => incComp_congr hf hg)⟩

instance : Monoid MapClass where
  one_mul p := by
    induction p using Quotient.inductionOn with
    | h p => rfl
  mul_one p := by
    induction p using Quotient.inductionOn with
    | h p => rfl
  mul_assoc p q r := by
    induction p,q,r using Quotient.inductionOn₃ with
    | h p q r => rfl

noncomputable def MapClass.repr (p : MapClass) : ℕ → ℕ := p.out.val

theorem MapClass.strictMono_repr (p : MapClass) : StrictMono p.repr := p.out.property

private theorem repr_eq_class {p : MapClass} (f : IncreasingMap)
    (h : (⟦f⟧ : MapClass) = p) : TailEq p.repr f.val := by
  exact Quotient.exact (p.out_eq.trans h.symm)

theorem MapClass.one_repr : TailEq (1 : MapClass).repr id :=
  repr_eq_class incId rfl

theorem MapClass.mul_repr (p q : MapClass) :
    TailEq (p*q).repr (p.repr ∘ q.repr) := by
  apply repr_eq_class (incComp p.out q.out)
  change @Mul.mul MapClass _ (⟦p.out⟧) (⟦q.out⟧) = p*q
  rw [p.out_eq,q.out_eq]
  rfl

theorem MapClass.faithful (p q : MapClass) (h : TailEq p.repr q.repr) : p = q := by
  exact p.out_eq.symm.trans ((Quotient.sound h).trans q.out_eq)

theorem MapClass.noFixed {p : MapClass} (hp : p ≠ 1) :
    ∃ N, ∀ n ≥ N, n < p.repr n := by
  have hge : ∀ n, n ≤ p.repr n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have hh : p.repr n < p.repr (n+1) := p.strictMono_repr (Nat.lt_succ_self n)
      change n+1 ≤ p.repr (n+1)
      omega
  have hx : ∃ n, n < p.repr n := by
    by_contra! h
    apply hp
    apply MapClass.faithful
    have he : p.repr = id := funext (fun n => (hge n).antisymm (h n) |>.symm)
    rw [he]
    exact TailEq.symm MapClass.one_repr
  obtain ⟨N,hN⟩ := hx
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simpa using hN
  | succ k ih =>
    have hh : p.repr (N+k) < p.repr (N+k+1) :=
      p.strictMono_repr (Nat.lt_succ_self (N+k))
    change N+k+1 < p.repr (N+k+1)
    omega

/-- A genuine submonoid of finite-error increasing map classes is a map
system exactly when the comparison and right-gcd conditions hold. -/
noncomputable def mapSystemOfSubmonoid (P : Submonoid MapClass)
    (compare : ∀ p q : P, (range (p.val.repr) ∩ range (q.val.repr)).Infinite →
      (∃ r : P, p = q*r) ∨ (∃ r : P, q = p*r))
    (gcd : P → P → P)
    (divides : ∀ p q, ∃ p' q', p = p'*gcd p q ∧ q = q'*gcd p q)
    (greatest : ∀ p q d, (∃ p', p = p'*d) → (∃ q', q = q'*d) →
      ∃ t, gcd p q = t*d) : MapSystem P where
  repr p := p.val.repr
  strictMono p := p.val.strictMono_repr
  one_repr := MapClass.one_repr
  mul_repr p q := MapClass.mul_repr p.val q.val
  faithful p q h := Subtype.ext (MapClass.faithful p.val q.val h)
  noFixed _ h := MapClass.noFixed (fun h' => h (Subtype.ext h'))
  compare := compare
  gcd := gcd
  gcd_divides := divides
  gcd_greatest := greatest


/-- Extend a strictly increasing tail whose value at its starting point is at
least that point to a total strictly increasing representative. -/
theorem extend_tail (N : ℕ) (h : ℕ → ℕ)
    (hmono : ∀ i j, N ≤ i → i < j → h i < h j) (hN : N ≤ h N) :
    ∃ k : IncreasingMap, ∀ n ≥ N, k.val n = h n := by
  let k (n : ℕ) := if n < N then h N - N + n else h n
  have hk : StrictMono k := by
    intro i j hij
    by_cases hj : j < N
    · have hi : i < N := hij.trans hj
      simp [k,hi,hj,hij]
    · have hj' : N ≤ j := Nat.le_of_not_gt hj
      by_cases hi : i < N
      · simp only [k, ite_eq_left hi, ite_eq_right hj]
        have hr : h N ≤ h j := by
          rcases hj'.eq_or_lt with rfl|h
          · exact le_rfl
          · exact (hmono N j le_rfl h).le
        omega
      · simp only [k, ite_eq_right hi,ite_eq_right hj]
        exact hmono i j (Nat.le_of_not_gt hi) hij
  exact ⟨⟨k,hk⟩,fun n hn => ite_eq_right (not_lt_of_ge hn)⟩

/-- Actual inverse factor along a suitably sparse range, not an axiom of the
normal-form construction. -/
theorem MapClass.factor_sparse (g w : MapClass)
    (hg : AlmostSubset (range g.repr) (range w.repr))
    (hsparse : ∃ N, ∀ n ≥ N, w.repr n < g.repr n) :
    ∃ h : MapClass, w*h = g := by
  classical
  obtain ⟨N,hN⟩ := almostSubset_iff_eventually.mp hg
  obtain ⟨K,hK⟩ := hsparse
  let L := max N K
  have hit (n : ℕ) (hn : L ≤ n) : ∃ i, w.repr i = g.repr n :=
    hN (g.repr n) (by
      have hge : ∀ n, n ≤ g.repr n := by
        intro n
        induction n with
        | zero => omega
        | succ n ih =>
          have hh : g.repr n < g.repr (n+1) := g.strictMono_repr (Nat.lt_succ_self n)
          change n+1 ≤ g.repr (n+1)
          omega
      exact (le_trans (le_trans (le_max_left N K) hn) (hge n))) (mem_range_self n)
  let h (n : ℕ) := if hn : L ≤ n then (hit n hn).choose else 0
  have hh (n : ℕ) (hn : L ≤ n) : w.repr (h n) = g.repr n := by
    simpa [h,hn] using (hit n hn).choose_spec
  have hm : ∀ i j, L ≤ i → i < j → h i < h j := by
    intro i j hi hij
    have hj : L ≤ j := hi.trans hij.le
    by_contra hc
    have hab := w.strictMono_repr.monotone (Nat.le_of_not_gt hc)
    rw [hh i hi,hh j hj] at hab
    exact (not_le_of_gt (g.strictMono_repr hij)) hab
  have hL : L ≤ h L := by
    by_contra hc
    have hc' : h L ≤ L := (Nat.lt_of_not_ge hc).le
    have hh' := w.strictMono_repr.monotone hc'
    rw [hh L le_rfl] at hh'
    exact (not_le_of_gt (hK L (le_max_right N K))) hh'
  obtain ⟨v,hv⟩ := extend_tail L h hm hL
  refine ⟨⟦v⟧,?_⟩
  apply MapClass.faithful
  have he := MapClass.mul_repr w (⟦v⟧ : MapClass)
  have hr : TailEq (MapClass.repr (⟦v⟧ : MapClass)) v.val := repr_eq_class v rfl
  apply TailEq.trans he
  apply TailEq.trans (TailEq.comp_left hr w.repr)
  apply (finite_lt_nat L).subset
  intro n hn
  by_contra hlt
  have hn' : L ≤ n := Nat.le_of_not_gt hlt
  exact hn (by simp [hv n hn',hh n hn'])


theorem MapClass.left_cancel (p q r : MapClass) (he : p*q = p*r) : q = r := by
  apply MapClass.faithful
  have hh : TailEq (p.repr ∘ q.repr) (p.repr ∘ r.repr) := by
    apply TailEq.trans (MapClass.mul_repr p q).symm
    rw [he]
    exact MapClass.mul_repr p r
  exact hh.subset (fun _ hn he => hn (p.strictMono_repr.injective he))

theorem MapClass.range_mul (p q : MapClass) :
    SetEqFin (range (p*q).repr) (p.repr '' range q.repr) := by
  simpa only [← image_univ, image_image, Function.comp_def] using
    (MapClass.mul_repr p q).image (univ : Set ℕ)

theorem MapClass.range_factor (g w h : MapClass) (he : w*h = g) :
    SetEqFin (range h.repr) (w.repr ⁻¹' range g.repr) := by
  have hh := MapClass.range_mul w h
  rw [he] at hh
  have hp := SetEqFin.preimage (SetEqFin.symm hh) w.strictMono_repr.injective
  rw [preimage_image_eq _ w.strictMono_repr.injective] at hp
  exact hp

/-- All representatives of the identity agree modulo finite with the whole
carrier, so the identity denominator is active. -/
theorem MapClass.range_one : SetEqFin (range (1 : MapClass).repr) univ := by
  simpa only [← image_univ, image_id] using MapClass.one_repr.image (univ : Set ℕ)


def MapClass.ofIncreasing (f : ℕ → ℕ) (hf : StrictMono f) : MapClass := ⟦⟨f,hf⟩⟧

theorem MapClass.repr_ofIncreasing (f : ℕ → ℕ) (hf : StrictMono f) :
    TailEq (MapClass.ofIncreasing f hf).repr f :=
  repr_eq_class ⟨f,hf⟩ rfl

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
