import Formalizations.PullbackSpectrumMAD.Distinguished

/-! Sparse sequences and the actual invariant Zorn construction used in the towers. -/
namespace PullbackSpectrumMAD
open Set

def RowFinite {X : Type} (c : X → ℤ) (s : Set X) : Prop :=
  ∀ j : ℤ, (s ∩ c ⁻¹' {j}).Finite

theorem rowFinite_bounded {X : Type} {c : X → ℤ} {s : Set X}
    (h : RowFinite c s) (n : ℕ) : (s ∩ {x | (c x).natAbs ≤ n}).Finite := by
  refine ((finite_Icc (-(n : ℤ)) (n : ℤ)).biUnion (fun j _ => h j)).subset ?_
  rintro x ⟨hx,hx'⟩
  refine mem_iUnion₂.mpr ⟨c x, ?_, hx, rfl⟩
  change -(n : ℤ) ≤ c x ∧ c x ≤ (n : ℤ)
  change (c x).natAbs ≤ n at hx'
  omega

def GapSeq {X : Type} (v : X → ℕ) (e : ℕ → X) : Prop :=
  ∀ m n, m < n → v (e m) + n < v (e n)

theorem gap_injective {X : Type} {v : X → ℕ} {e : ℕ → X} (h : GapSeq v e) :
    Function.Injective e := by
  intro m n eq
  rcases lt_trichotomy m n with hmn|rfl|hnm
  · have hg := h m n hmn
    rw [eq] at hg
    omega
  · rfl
  · have hg := h n m hnm
    rw [eq] at hg
    omega

theorem twoGapSeq {X : Type} {s : Set X} (hs : s.Infinite)
    (v w : X → ℕ)
    (hv : ∀ n, (s ∩ {x | v x ≤ n}).Finite)
    (hw : ∀ n, (s ∩ {x | w x ≤ n}).Finite) :
    ∃ e : ℕ → X, (∀ n, e n ∈ s) ∧ GapSeq v e ∧ GapSeq w e := by
  classical
  have hchoose (N : ℕ) : ∃ x ∈ s, N < v x ∧ N < w x := by
    obtain ⟨x,hx,hn⟩ := hs.exists_notMem_finite ((hv N).union (hw N))
    exact ⟨x,hx, lt_of_not_ge fun h => hn (Or.inl ⟨hx,h⟩),
      lt_of_not_ge fun h => hn (Or.inr ⟨hx,h⟩)⟩
  let get (n : ℕ) := (hchoose n).choose
  have hg (n) := (hchoose n).choose_spec
  let e : ℕ → X := Nat.rec (get 0)
    (fun n x => get (max (v x) (w x) + n + 1))
  have hm (n) : e n ∈ s := by
    cases n <;> exact (hg _).1
  have hvstep (n) : v (e n) + n + 1 < v (e (n+1)) :=
    (Nat.add_le_add_right (Nat.add_le_add_right (le_max_left (v (e n)) (w (e n))) n) 1).trans_lt (hg _).2.1
  have hwstep (n) : w (e n) + n + 1 < w (e (n+1)) :=
    (Nat.add_le_add_right (Nat.add_le_add_right (le_max_right (v (e n)) (w (e n))) n) 1).trans_lt (hg _).2.2
  have makeGap (z : X → ℕ) (hstep : ∀ n, z (e n) + n + 1 < z (e (n+1))) :
      GapSeq z e := by
    have hm : Monotone (z ∘ e) := (strictMono_nat_of_lt_succ fun n => by
      dsimp
      have h := hstep n
      omega).monotone
    intro m n hmn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have he : z (e m) ≤ z (e k) := hm (by omega)
    have h := hstep k
    change z (e m) + (k+1) < z (e (k+1))
    omega
  exact ⟨e,hm,makeGap v hvstep,makeGap w hwstep⟩

theorem coordinate_close {a b d : ℤ} (h : a = b+d) :
    a.natAbs ≤ b.natAbs+d.natAbs ∧ b.natAbs ≤ a.natAbs+d.natAbs := by
  subst a
  refine ⟨Int.natAbs_add_le _ _,?_⟩
  have hr : b = b+d-d := by omega
  calc
    b.natAbs = (b+d-d).natAbs := congrArg Int.natAbs hr
    _ ≤ (b+d).natAbs + d.natAbs := Int.natAbs_sub_le _ _

/-- Translates of any sparse coordinate have finite intersection for distinct offsets. -/
theorem sparse_intersection {X : Type} {e : ℕ → X} {c : X → ℤ}
    (h : GapSeq (fun x => (c x).natAbs) e)
    (f g : X → X) (a b : ℤ) (hab : a ≠ b)
    (hf : ∀ x, c (f x) = c x + a) (hg : ∀ x, c (g x) = c x + b) :
    (f '' range e ∩ g '' range e).Finite := by
  refine ((finite_Iic ((a-b).natAbs)).image (f ∘ e)).subset ?_
  rintro _ ⟨⟨_,⟨m,rfl⟩,rfl⟩,_,⟨n,rfl⟩,he⟩
  have hcoord : c (e n) = c (e m)+(a-b) := by
    have h' := congrArg c he
    rw [hf,hg] at h'
    omega
  have hclose := coordinate_close hcoord
  refine ⟨m,?_ ,rfl⟩
  change m ≤ (a-b).natAbs
  rcases lt_trichotomy m n with hmn|hmn|hnm
  · have h' := h m n hmn
    dsimp at h'
    omega
  · subst n
    omega
  · have h' := h n m hnm
    dsimp at h'
    omega

structure ShiftAction (G X : Type) [AddGroup G] where
  act : G → X ≃ X
  zero : act 0 = Equiv.refl X
  add : ∀ g h, act (g+h) = (act h).trans (act g)

namespace ShiftAction
variable {G X : Type} [AddGroup G] (T : ShiftAction G X)

def Orbit (s : Set X) : Set (Set X) := range (fun g : G => T.act g '' s)

def Invariant (A : Set (Set X)) : Prop := ∀ s ∈ A, ∀ g, T.act g '' s ∈ A

theorem shift_image (g h : G) (s : Set X) :
    T.act g '' (T.act h '' s) = T.act (g+h) '' s := by
  rw [image_image,T.add]
  rfl

theorem inv_image (g : G) (s : Set X) :
    T.act (-g) '' (T.act g '' s) = s := by
  rw [T.shift_image,neg_add_cancel,T.zero]
  simp

theorem orbit_invariant (s : Set X) : T.Invariant (T.Orbit s) := by
  rintro _ ⟨h,rfl⟩ g
  exact ⟨g+h,(T.shift_image g h s).symm⟩

theorem orbit_self (s : Set X) : s ∈ T.Orbit s := by
  refine ⟨0,?_⟩
  change T.act 0 '' s = s
  rw [T.zero]
  simp

theorem image_orthogonal {A : Set (Set X)} (hA : T.Invariant A)
    {s : Set X} (hs : Orthogonal A s) (g : G) : Orthogonal A (T.act g '' s) := by
  intro a ha
  have h := hs _ (hA a ha (-g))
  have hf := h.image (T.act g)
  rw [image_inter (T.act g).injective,T.shift_image,add_neg_cancel,T.zero] at hf
  simpa using hf

theorem ad_union_of_orthogonal {A B : Set (Set X)} (hA : AD A) (hB : AD B)
    (h : ∀ b ∈ B, Orthogonal A b) : AD (A ∪ B) := by
  refine ⟨?_,?_⟩
  · intro a ha
    rcases ha with ha | ha
    · exact hA.1 a ha
    · exact hB.1 a ha
  · intro a ha b hb hn
    rcases ha with ha | ha <;> rcases hb with hb|hb
    · exact hA.2 a ha b hb hn
    · rw [inter_comm]; exact h b hb a ha
    · exact h a ha b hb
    · exact hB.2 a ha b hb hn

/-- General invariant restricted completion, with no assumed maximal host extension.
The local thinning premise is discharged by the sparse gap construction
for each concrete coordinate action. -/
theorem invariantCompletion {A P : Set (Set X)}
    (hA : AD A) (hiA : T.Invariant A)
    (thin : ∀ s ∈ P, s.Infinite → ∃ t ⊆ s, t.Infinite ∧
      AD (T.Orbit t) ∧ T.Orbit t ⊆ P) :
    ∃ B, A ⊆ B ∧ B ⊆ A ∪ P ∧ AD B ∧ T.Invariant B ∧
      ∀ s ∈ P, s.Infinite → ∃ b ∈ B, (s ∩ b).Infinite := by
  classical
  let C : Set (Set (Set X)) := {B | A ⊆ B ∧ B ⊆ A ∪ P ∧ AD B ∧ T.Invariant B}
  have start : A ∈ C := ⟨Subset.rfl,subset_union_left,hA,hiA⟩
  obtain ⟨B,hAB,hmax⟩ := zorn_subset_nonempty C (by
    intro c hc hchain hcne
    refine ⟨⋃₀ c, ?_, ?_⟩
    · obtain ⟨B,hB⟩ := hcne
      refine ⟨(hc hB).1.trans (subset_sUnion_of_mem hB), ?_, ?_, ?_⟩
      · intro a ha
        obtain ⟨K,hK,ha⟩ := mem_sUnion.mp ha
        exact (hc hK).2.1 ha
      · refine ⟨?_, ?_⟩
        · intro a ha
          obtain ⟨K,hK,ha⟩ := mem_sUnion.mp ha
          exact (hc hK).2.2.1.1 a ha
        · intro a ha b hb hn
          obtain ⟨K,hK,ha⟩ := mem_sUnion.mp ha
          obtain ⟨L,hL,hb⟩ := mem_sUnion.mp hb
          rcases hchain.total hK hL with h | h
          · exact (hc hL).2.2.1.2 a (h ha) b hb hn
          · exact (hc hK).2.2.1.2 a ha b (h hb) hn
      · intro a ha g
        obtain ⟨K,hK,ha⟩ := mem_sUnion.mp ha
        exact mem_sUnion.mpr ⟨K,hK,(hc hK).2.2.2 a ha g⟩
    · exact fun _ h => subset_sUnion_of_mem h) A start
  have hB : B ∈ C := hmax.prop
  refine ⟨B,hAB,hB.2.1,hB.2.2.1,hB.2.2.2,?_⟩
  intro s hsP hs
  by_contra! h
  obtain ⟨t,hts,hti,htad,htP⟩ := thin s hsP hs
  have ht : Orthogonal B t := fun a ha => (h a ha).subset (inter_subset_inter_left _ hts)
  have ho : ∀ a ∈ T.Orbit t, Orthogonal B a := by
    rintro _ ⟨g,rfl⟩
    exact T.image_orthogonal hB.2.2.2 ht g
  have hin : B ∪ T.Orbit t ∈ C := by
    refine ⟨hAB.trans subset_union_left,union_subset hB.2.1 (htP.trans subset_union_right),
      ad_union_of_orthogonal hB.2.2.1 htad ho,?_⟩
    intro a ha g
    rcases ha with ha|ha
    · exact Or.inl (hB.2.2.2 a ha g)
    · exact Or.inr (T.orbit_invariant t a ha g)
  have he := hmax.eq_of_le hin subset_union_left
  have hb : t ∈ B := he ▸ (Or.inr (T.orbit_self t) : t ∈ B ∪ T.Orbit t)
  exact hti (by simpa using ht t hb)

end ShiftAction
end PullbackSpectrumMAD
