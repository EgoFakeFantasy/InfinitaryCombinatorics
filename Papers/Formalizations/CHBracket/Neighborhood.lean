import Formalizations.CHBracket.Faces

/-!
# The finite restrictions form a predense family

Every neighbourhood of an address contains a uniform finite box.
This lets a stronger condition decide any existing finite face by
refining its own address chart.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

variable {n : ℕ} {S : Finset Λ} {w : Λ → Word n} {x : A Λ}

omit [LinearOrder Λ] in
theorem box {B : Set (A Λ)} (u : B ∈ 𝓝 x) :
    ∃ (S : Finset Λ) (n : ℕ), ∀ y, Fits S (fun i => clip n (x i)) y → y ∈ B := by
  obtain ⟨T,l,o,hx⟩ := mem_nhds_iff.mp u
  obtain ⟨S,U,hU,sub⟩ := isOpen_pi_iff.mp o x hx
  choose m hm using fun i : ↥S =>
    Agree.inside ((hU i i.property).1.mem_nhds (hU i i.property).2)
  obtain ⟨n,hn⟩ := Finite.exists_le m
  refine ⟨S,n,fun y hy => l (sub ?_)⟩
  intro i hi
  exact hm ⟨i,hi⟩ _ ((Agree.of_clip (hy i hi).symm).shorten (hn ⟨i,hi⟩))

theorem clip_flat (n : ℕ) : Flat (clip n) :=
  fun x => (Agree.nhds x n).mono fun _ e => e.clip_eq.symm

omit [LinearOrder Λ] in
theorem digit_flat (i : Λ) (n : ℕ) : Flat (fun x : A Λ => clip n (x i)) :=
  (clip_flat n).comp (continuous_apply i)

omit [LinearOrder Λ] in
theorem Fits.near (e : Fits S w x) : ∀ᶠ y in 𝓝 x, Fits S w y :=
  S.finite_toSet.eventually_all.mpr (fun i hi =>
    (digit_flat i n x).mono fun _ h => h.trans (e i hi))

namespace Plan
variable {p q : Full D}

theorem subbox (le : q ≤ p) {B : Set (A Λ)} (e : B ∈ 𝓝 (pull le x)) (U : Finset Λ) :
    ∃ r, ∃ l : r ≤ q, ↑U ⊆ r.supp ∧ ∀ y, pull (l.trans le) y ∈ B := by
  obtain ⟨S,m,hS⟩ := box ((tri_pull le).cont.continuousAt.preimage_mem_nhds e)
  let a (i : Λ) := clip m (x i)
  let l := q.part_le (S ∪ U) a
  refine ⟨_,l,fun _ h => .inr (Finset.mem_union_right _ h),fun y => ?_⟩
  have eq : pull (l.trans le) y = pull le (tag (S ∪ U) a y) :=
    p.chart.inj ((apply_pull (l.trans le) _).trans (apply_pull le _).symm)
  rw [eq]
  exact hS _ fun i hi => tag_fits _ _ _ _ (Finset.mem_union_left _ hi)

theorem predense (le : q ≤ p) (S : Finset Λ) (n : ℕ) :
    ∃ r ≤ q, ∃ w : Λ → Word n, r ≤ p.part S w := by
  let x : A Λ := default
  let w (i : Λ) := clip n (pull le x i)
  have h : Fits S w (pull le x) := fun _ _ => rfl
  obtain ⟨r,l,sub,fits⟩ := subbox le (B := {z | Fits S w z}) h.near S
  exact ⟨r,l,w,(part_iff (l.trans le) sub).mpr fits⟩

theorem separate {v : Λ → Word n} {i : Λ} (hi : i ∈ S) (e : w i ≠ v i) :
    ¬ ∃ r, r ≤ p.part S w ∧ r ≤ p.part S v := by
  rintro ⟨r,hw,hv⟩
  exact e ((fits_of_part hw default i hi).symm.trans (fits_of_part hv default i hi))

/-- Relative to the current parameterization, a condition cannot
force the face unless all its addresses satisfy the finite test. -/
theorem forced_fits (le : q ≤ p) (u : cone q ≤ cone (p.part S w)) (x : A Λ) :
    Fits S w (pull le x) := by
  let v (i : Λ) := clip n (pull le x i)
  have h : Fits S v (pull le x) := fun _ _ => rfl
  obtain ⟨r,l,sub,fits⟩ := subbox le (B := {z | Fits S v z}) h.near S
  have meet := (cone_mono l).trans u
  obtain ⟨t,tr,tw⟩ := (cone_compat (p := r) (q := p.part S w)).mp
    (by rw [inf_eq_left.mpr meet]; exact cone_pos _)
  exact fun i hi => not_not.mp fun ne => separate hi ne
    ⟨t,tr.trans ((part_iff (l.trans le) sub).mpr fits),tw⟩

end Plan

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
