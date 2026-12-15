import InfinitaryCombinatorics.Forcing.MadMillerCohen
import InfinitaryCombinatorics.Forcing.CohenSquare
import InfinitaryCombinatorics.MAD.SacksTrace
import InfinitaryCombinatorics.Invariants.Category
import InfinitaryCombinatorics.MAD.Katetov

/-!
# Trace of the meagre ideal on finite binary strings

Hrušák–Kurilić, as stated by Brendle–Yatabe (2005), Theorem 2.4.8.
Use unboundedly many visits, not topological closure of the set of
strings. PiNat.res adds new digits at the head, so extensions are
written with the suffix relation.
-/

namespace InfinitaryCombinatorics.Forcing.Cohen

open Set TopologicalSpace SetIdeal Invariants
open Sacks (Space patch visits)

variable {W : Set (List Bool)} {s t : List Bool}

def Avoiding (W : Set (List Bool)) : Prop :=
  ∀ s, ∃ t, s <:+ t ∧ ∀ u, t <:+ u → u ∉ W

theorem res_suffix (x : Space) {m n : ℕ} (h : m ≤ n) : PiNat.res x m <:+ PiNat.res x n := by
  induction n, h using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ n _ ih => exact ih.trans (List.suffix_cons _ _)

theorem patch_ne (s : List Bool) : (patch s).Nonempty := by
  induction s with
  | nil => exact ⟨fun _ => false,rfl⟩
  | cons b s ih =>
    obtain ⟨x,hx⟩ := ih
    let y := fun i => if i < s.length then x i else b
    have e : PiNat.res y s.length = PiNat.res x s.length :=
      PiNat.res_eq_res.mpr fun _ hi => if_pos hi
    refine ⟨y,?_⟩
    change y s.length :: PiNat.res y s.length = b :: s
    rw [e,show PiNat.res x s.length = s from hx]
    simp [y]

theorem patch_clopen (s : List Bool) : IsClopen (patch s) := by
  obtain ⟨x,hx⟩ := patch_ne s
  have e : PiNat.cylinder x s.length = patch s := by
    rw [PiNat.cylinder_eq_res,show PiNat.res x s.length = s from hx]
    rfl
  rw [← e]
  exact ⟨by rw [PiNat.cylinder_eq_pi]; exact isClosed_set_pi fun _ _ => isClosed_singleton,
    PiNat.isOpen_cylinder _ _ _⟩

theorem patch_anti (st : s <:+ t) : patch t ⊆ patch s := by
  intro x hx
  have h := res_suffix x st.length_le
  rw [show PiNat.res x t.length = t from hx] at h
  change PiNat.res x s.length = s
  have eq := List.suffix_iff_eq_drop.mp h
  rw [PiNat.res_length] at eq
  exact eq.trans (List.suffix_iff_eq_drop.mp st).symm

theorem patch_res (x : Space) (n : ℕ) : patch (PiNat.res x n) = PiNat.cylinder x n := by
  rw [PiNat.cylinder_eq_res]
  simp only [patch,PiNat.res_length]

private theorem meagre_comp {U : Set Space} (op : IsOpen U) (de : Dense U) :
    IsMeagre Uᶜ :=
  IsNowhereDense.isMeagre (isClosed_isNowhereDense_iff_compl.mpr
    (by rw [compl_compl]; exact ⟨op,de⟩)).2

/-- A dense system of avoiding cones makes even the closure of the
infinite-visit set nowhere dense. -/
theorem Avoiding.meagre (h : Avoiding W) : IsMeagre (visits W) := by
  let U := ⋃ t : List Bool, ⋃ (_ : ∀ u, t <:+ u → u ∉ W), patch t
  have op : IsOpen U := isOpen_iUnion fun t => isOpen_iUnion fun _ => (patch_clopen t).2
  have de : Dense U := by
    apply dense_iff_inter_open.mpr
    rintro V ho ⟨x,hx⟩
    obtain ⟨n,sub⟩ := Cichon.cylinder_inside ho hx
    obtain ⟨t,l,a⟩ := h (PiNat.res x n)
    obtain ⟨y,hy⟩ := patch_ne t
    rw [← patch_res] at sub
    exact ⟨y,sub (patch_anti l hy),mem_iUnion₂.mpr ⟨t,a,hy⟩⟩
  apply IsMeagre.mono _ (meagre_comp op de)
  intro x hx hU
  obtain ⟨t,a,ht⟩ := mem_iUnion₂.mp hU
  obtain ⟨n,l,hn⟩ := hx t.length
  have st := res_suffix x l
  rw [show PiNat.res x t.length = t from ht] at st
  exact a _ st hn

/-- On a cone above which W stays dense, the limsup is comeagre
in that cone. We only need its nonmeagreness here. -/
theorem visits_not_meagre (hit : ∀ t, s <:+ t → ∃ u, t <:+ u ∧ u ∈ W) :
    ¬ IsMeagre (visits W) := by
  let U (m : ℕ) := (patch s)ᶜ ∪ ⋃ u ∈ W, ⋃ (_ : m ≤ u.length), patch u
  have op (m : ℕ) : IsOpen (U m) :=
    (patch_clopen s).1.isOpen_compl.union (isOpen_iUnion fun u => isOpen_iUnion fun _ =>
      isOpen_iUnion fun _ => (patch_clopen u).2)
  have de (m : ℕ) : Dense (U m) := by
    apply dense_iff_inter_open.mpr
    rintro V ho ⟨x,hx⟩
    by_cases mem : x ∈ patch s
    · obtain ⟨n,sub⟩ := Cichon.cylinder_inside ho hx
      let k := max n (max m s.length)
      have ls : s.length ≤ k := (le_max_right _ _).trans (le_max_right _ _)
      have l := res_suffix x ls
      rw [show PiNat.res x s.length = s from mem] at l
      obtain ⟨u,ext,hu⟩ := hit _ l
      obtain ⟨y,hy⟩ := patch_ne u
      have le : m ≤ u.length := ((le_max_left m s.length).trans (le_max_right n _)).trans
        ((PiNat.res_length x k).ge.trans ext.length_le)
      have inV : patch (PiNat.res x k) ⊆ V := by
        rw [patch_res]
        exact (PiNat.cylinder_anti x (le_max_left _ _)).trans sub
      exact ⟨y,inV (patch_anti ext hy),.inr (mem_iUnion₂.mpr ⟨u,hu,mem_iUnion.mpr ⟨le,hy⟩⟩)⟩
    exact ⟨x,hx,.inl mem⟩
  intro small
  apply not_isMeagre_of_isOpen (patch_clopen s).2 (patch_ne s)
  apply IsMeagre.mono _ (small.union (isMeagre_iUnion fun m => meagre_comp (op m) (de m)))
  intro x hx
  apply or_iff_not_imp_right.mpr
  intro out m
  have hu : x ∈ U m := by_contra fun bad => out (mem_iUnion.mpr ⟨m,bad⟩)
  obtain ⟨u,hw,h⟩ := mem_iUnion₂.mp (Or.resolve_left hu (fun hn => hn hx))
  obtain ⟨l,hx'⟩ := mem_iUnion.mp h
  exact ⟨u.length,l,(show PiNat.res x u.length = u from hx').symm ▸ hw⟩

theorem visits_meagre_iff : IsMeagre (visits W) ↔ Avoiding W := by
  refine ⟨fun h s => ?_,Avoiding.meagre⟩
  by_contra! bad
  exact visits_not_meagre (s := s) (W := W) bad h

/-- This is tr(M), not the trace of the countable or null ideal. -/
def trace : SetIdeal (List Bool) where
  Small W := IsMeagre (visits {w | W w})
  empty_small := Avoiding.meagre (fun s => ⟨s,List.suffix_refl _,fun _ _ h => h⟩)
  subset_small := by
    intro U V h l
    apply IsMeagre.mono _ h
    intro x hx m
    obtain ⟨n,r,hn⟩ := hx m
    exact ⟨n,r,l _ hn⟩
  union_small := by
    intro U V h k
    apply visits_meagre_iff.mpr
    intro s
    obtain ⟨t,l,a⟩ := visits_meagre_iff.mp h s
    obtain ⟨u,m,b⟩ := visits_meagre_iff.mp k t
    exact ⟨u,l.trans m,fun v nv e => e.elim (a v (m.trans nv)) (b v nv)⟩

theorem trace_small : trace.Small (· ∈ W) ↔ IsMeagre (visits W) := Iff.rfl

theorem trace_avoiding : trace.Small (· ∈ W) ↔ Avoiding W :=
  visits_meagre_iff

theorem trace_admissible : Admissible trace := by
  constructor
  · exact visits_not_meagre (s := []) (W := univ) fun t _ => ⟨t,List.suffix_refl _,mem_univ t⟩
  intro s
  apply trace_avoiding.mpr
  intro t
  let u := List.replicate (s.length+1) false ++ t
  refine ⟨u,List.suffix_append _ _,fun v l e => ?_⟩
  have h := l.length_le
  rw [show v = s from e] at h
  simp only [u,List.length_append,List.length_replicate] at h
  omega

theorem positive_cone (h : Positive trace W) :
    ∃ s, ∀ t, s <:+ t → ∃ u, t <:+ u ∧ u ∈ W := by
  by_contra! bad
  apply h
  exact trace_avoiding.mpr bad

end InfinitaryCombinatorics.Forcing.Cohen
