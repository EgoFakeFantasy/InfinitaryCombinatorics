import Formalizations.MeetingMADBoundary.Completed
import InfinitaryCombinatorics.Forcing.CohenTrace

namespace Formalizations.MeetingMADBoundary
open Set Cardinal InfinitaryCombinatorics InfinitaryCombinatorics.Invariants
open InfinitaryCombinatorics.MADTheory InfinitaryCombinatorics.SetIdeal
open InfinitaryCombinatorics.Forcing
open Sacks (Space patch visits)

theorem patch_cons_digit {x : Space} {s : List Bool} {b : Bool}
    (h : x ∈ patch (b :: s)) : x s.length = b := by
  change PiNat.res x (s.length+1) = b :: s at h
  rw [PiNat.res_succ] at h
  exact (List.cons.inj h).1

/-- The finite word is extended by a final true marker and zeros.
The marker distinguishes all word lengths, even after arbitrary
previous zero digits. -/
noncomputable def nodeCode (s : List Bool) : Space :=
  let x := Classical.choose (Cohen.patch_ne (true :: s))
  fun i => if i ≤ s.length then x i else false

theorem nodeCode_marked (s : List Bool) : nodeCode s ∈ patch (true :: s) := by
  let x := Classical.choose (Cohen.patch_ne (true :: s))
  have hx : x ∈ patch (true :: s) := Classical.choose_spec (Cohen.patch_ne (true :: s))
  have he : PiNat.res (nodeCode s) (s.length+1) = PiNat.res x (s.length+1) :=
    PiNat.res_eq_res.mpr fun i hi => by
      change (if i ≤ s.length then x i else false) = x i
      exact ite_eq_left (by omega)
  exact he.trans hx

theorem nodeCode_mem (s : List Bool) : nodeCode s ∈ patch s :=
  Cohen.patch_anti (List.suffix_cons _ _) (nodeCode_marked s)

theorem nodeCode_marker (s : List Bool) : nodeCode s s.length = true :=
  patch_cons_digit (nodeCode_marked s)

theorem nodeCode_zero_tail (s : List Bool) {n : ℕ} (h : s.length < n) :
    nodeCode s n = false := by simp [nodeCode,not_le_of_gt h]

theorem nodeCode_injective : Function.Injective nodeCode := by
  intro s t h
  have hl : s.length = t.length := by
    rcases lt_trichotomy s.length t.length with hst | he | hts
    · have h0 := nodeCode_zero_tail s hst
      rw [h,nodeCode_marker] at h0
      contradiction
    · exact he
    · have h0 := nodeCode_zero_tail t hts
      rw [← h,nodeCode_marker] at h0
      contradiction
  have hs : PiNat.res (nodeCode s) s.length = s := nodeCode_mem s
  have ht : PiNat.res (nodeCode t) t.length = t := nodeCode_mem t
  rw [h,hl,ht] at hs
  exact hs.symm

/-- An actual countable dense set of eventually-zero Cantor reals. -/
theorem nodeCode_dense : Dense (range nodeCode) := by
  apply dense_iff_inter_open.mpr
  rintro V ho ⟨x,hx⟩
  obtain ⟨n,hn⟩ := Cichon.cylinder_inside ho hx
  rw [← Cohen.patch_res] at hn
  exact ⟨nodeCode (PiNat.res x n),hn (nodeCode_mem _),mem_range_self _⟩

theorem cantor_singleton_nowhere_dense (x : Space) : IsNowhereDense ({x} : Set Space) := by
  have hd : Dense (({x} : Set Space)ᶜ) := by
    apply dense_iff_inter_open.mpr
    rintro V ho ⟨y,hy⟩
    by_cases h : y = x
    · subst y
      obtain ⟨n,sub⟩ := Cichon.cylinder_inside ho hy
      rw [← Cohen.patch_res] at sub
      obtain ⟨z,hz⟩ := Cohen.patch_ne ((!(x n)) :: PiNat.res x n)
      refine ⟨z,sub (Cohen.patch_anti (List.suffix_cons _ _) hz),?_⟩
      change z ≠ x
      intro he
      have hb := patch_cons_digit hz
      rw [PiNat.res_length,he] at hb
      cases x n <;> simp at hb
    · exact ⟨y,hy,h⟩
  exact (isClosed_isNowhereDense_iff_compl.mpr ⟨isClosed_singleton.isOpen_compl,hd⟩).2

theorem visits_subsingleton_avoiding {W : Set (List Bool)}
    (h : (visits W).Subsingleton) : Cohen.Avoiding W := by
  apply Cohen.visits_meagre_iff.mp
  by_cases hn : (visits W).Nonempty
  · obtain ⟨x,hx⟩ := hn
    exact (cantor_singleton_nowhere_dense x).isMeagre.mono
      (fun y hy => h hy hx)
  · have he : visits W = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [he]
    exact isNowhereDense_empty.isMeagre

/-- Above an avoiding cone t all nodes of W whose code can enter t
must be shorter than t. Such codes have a zero at t.length, so the
actual marked subcylinder (true :: t) avoids even these ancestors. -/
theorem avoiding_marked_patch {W : Set (List Bool)} {t : List Bool}
    (ht : ∀ u, t <:+ u → u ∉ W) :
    Disjoint (patch (true :: t)) (nodeCode '' W) := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨s,hs,rfl⟩
  by_cases hl : t.length ≤ s.length
  · have hsmall : nodeCode s ∈ patch t :=
      Cohen.patch_anti (List.suffix_cons _ _) hx
    have hsuf := Cohen.res_suffix (nodeCode s) hl
    rw [show PiNat.res (nodeCode s) t.length = t from hsmall,
      show PiNat.res (nodeCode s) s.length = s from nodeCode_mem s] at hsuf
    exact ht s hsuf hs
  · have h0 := nodeCode_zero_tail s (lt_of_not_ge hl)
    have h1 := patch_cons_digit hx
    rw [h0] at h1
    contradiction

theorem avoiding_image_nowhere_dense {W : Set (List Bool)} (h : Cohen.Avoiding W) :
    IsNowhereDense (nodeCode '' W) := by
  change interior (closure (nodeCode '' W)) = ∅
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨n,sub⟩ := Cichon.cylinder_inside isOpen_interior hx
  rw [← Cohen.patch_res] at sub
  obtain ⟨t,he,ht⟩ := h (PiNat.res x n)
  obtain ⟨y,hy⟩ := Cohen.patch_ne (true :: t)
  have hycl : y ∈ closure (nodeCode '' W) :=
    interior_subset (sub (Cohen.patch_anti he (Cohen.patch_anti (List.suffix_cons _ _) hy)))
  obtain ⟨z,hz,hzW⟩ := mem_closure_iff.mp hycl _ (Cohen.patch_clopen _).2 hy
  exact Set.disjoint_left.mp (avoiding_marked_patch ht) hz hzW

/-- The usual nowhere-dense ideal on a countable dense subset of
Cantor space, pulled back to the literal finite binary words by the
injective dense nodeCode. Smallness is ambient nowhere density. -/
def nodeNwd : SetIdeal (List Bool) where
  Small W := IsNowhereDense (nodeCode '' {s | W s})
  empty_small := by simp [isNowhereDense_empty]
  subset_small := fun h hsub => h.mono (image_mono hsub)
  union_small := by
    intro A B hA hB
    change IsNowhereDense (nodeCode '' ({s | A s} ∪ {s | B s}))
    rw [image_union]
    exact hA.union hB

theorem nodeNwd_admissible : Admissible nodeNwd := by
  constructor
  · intro h
    change IsNowhereDense (nodeCode '' (Set.univ : Set (List Bool))) at h
    rw [image_univ] at h
    change interior (closure (range nodeCode)) = ∅ at h
    rw [nodeCode_dense.closure_eq,interior_univ] at h
    exact Set.univ_nonempty.ne_empty h
  · intro s
    apply avoiding_image_nowhere_dense
    exact Cohen.trace_avoiding.mp (Cohen.trace_admissible.2 s)

/-- Ambient and relative nowhere density agree on a dense subspace;
this ensures nodeNwd is the usual topological ideal, not a trace-only
surrogate. -/
theorem dense_subspace_nwd_iff {A : Set Space} (hd : Dense A) (S : Set A) :
    IsNowhereDense ((Subtype.val : A → Space) '' S) ↔ IsNowhereDense S := by
  refine ⟨?_, fun h => h.image_val⟩
  intro h
  rw [isNowhereDense_iff_forall_notMem_nhds] at h ⊢
  intro x hx hcl
  have hh := hd.isDenseInducing_val.closure_image_mem_nhds hcl
  rw [closure_image_closure hd.isDenseInducing_val.continuous] at hh
  exact h x.val ⟨x,hx,rfl⟩ hh

noncomputable def nodePoint (s : List Bool) : range nodeCode :=
  ⟨nodeCode s,mem_range_self s⟩

theorem nodePoint_bijective : Function.Bijective nodePoint := by
  constructor
  · intro s t h
    exact nodeCode_injective (congrArg Subtype.val h)
  · rintro ⟨x,s,rfl⟩
    exact ⟨s,rfl⟩

theorem nodeNwd_small_iff_relative (W : Set (List Bool)) :
    nodeNwd.Small (· ∈ W) ↔ IsNowhereDense (nodePoint '' W) := by
  change IsNowhereDense (nodeCode '' W) ↔ _
  have he := dense_subspace_nwd_iff nodeCode_dense (nodePoint '' W)
  simpa only [image_image,Function.comp_def,nodePoint] using he

theorem one_visit_bank_katetov_nwd {E : Set (Set ℕ)} {p : List Bool → ℕ}
    (inj : Function.Injective p) (h : ∀ a ∈ E, (visits (p ⁻¹' a)).Subsingleton) :
    KatetovMap (generatedIdeal E) nodeNwd p := by
  apply katetovMap_generated_iff.mpr
  constructor
  · intro n
    by_cases hn : ∃ s, p s = n
    · obtain ⟨s,hs⟩ := hn
      exact nodeNwd.subset_small (nodeNwd_admissible.2 s)
        (fun t ht => inj (ht.trans hs.symm))
    · exact nodeNwd.subset_small nodeNwd.empty_small
        (fun t ht => (hn ⟨t,ht⟩).elim)
  · intro a ha
    exact avoiding_image_nowhere_dense (visits_subsingleton_avoiding (h a ha))

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] [NoMaxOrder α] [OrderBot α]

/-- The completed actual single-label system admits an INJECTIVE
Katětov reduction into the countable dense nowhere-dense ideal.
This is a ground obstruction, not a claim about arbitrary MADs. -/
theorem completed_katetov_nwd {D : CutSystem α} {E : Set (Set ℕ)}
    (ha : ADFamily E) (det : FullDetector D E) (Y : Set ℕ) (hp : ¬ InIdeal E Y)
    (terminal : E → Label α)
    (priv : ∀ a : E, ∃ t < (terminal a).stop, chosen D (terminal a).bit t = a.val)
    (follows : ∀ a : E, ∀ t < (terminal a).stop, AlmostSubset a.val (chosen D (terminal a).bit t))
    (nofork_bound : ∀ s, #((completedTree det Y hp terminal priv follows).cohort s) < boundingNumber) :
    ∃ p : List Bool → ℕ, Function.Injective p ∧ KatetovMap (generatedIdeal E) nodeNwd p := by
  obtain ⟨p,hi,h⟩ := completed_unique_visits ha det Y hp terminal priv follows nofork_bound
  exact ⟨p,hi,one_visit_bank_katetov_nwd hi h⟩

end Formalizations.MeetingMADBoundary