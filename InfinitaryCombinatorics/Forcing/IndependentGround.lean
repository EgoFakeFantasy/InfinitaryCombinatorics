import InfinitaryCombinatorics.Forcing.IndependentNames
import InfinitaryCombinatorics.Forcing.UltraGround
import InfinitaryCombinatorics.Invariants.Independence

/-! Specialization to two truth values recovers the original notion
of maximality, including the empty finite Boolean combination. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Independent
open PaperLib

private def toName : Set ℕ ≃ (ℕ → Prop) :=
  ⟨Set.Mem, Set.ofPred, fun _ => rfl, fun _ => rfl⟩

private theorem map_subset (p : Finset (Set ℕ)) (F : Set (Set ℕ)) :
    ↑(p.map toName.toEmbedding) ⊆ propFamily F ↔ ↑p ⊆ F := by
  constructor
  · intro h a ha
    exact h (Finset.mem_map.mpr ⟨a,ha,rfl⟩)
  · intro h a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    exact h hb

private theorem prop_combo (p q : Finset (Set ℕ)) :
    combo (B := Prop) (p.map toName.toEmbedding) (q.map toName.toEmbedding) = (cell p q).Mem := by
  funext n
  unfold combo
  simp only [iInf_Prop_eq, Finset.forall_mem_map]
  exact propext ⟨fun h => ⟨mem_iInter₂.mpr h.1,mem_iInter₂.mpr h.2⟩,
    fun h => ⟨mem_iInter₂.mp h.1,mem_iInter₂.mp h.2⟩⟩

theorem prop_cells (F : Set (Set ℕ)) :
    Cells (B := Prop) (propFamily F) = propFamily (cells F) := by
  ext a
  constructor
  · rintro ⟨p,q,hp,hq,d,rfl⟩
    obtain ⟨r,rfl⟩ := toName.finsetCongr.surjective p
    obtain ⟨t,rfl⟩ := toName.finsetCongr.surjective q
    rw [Equiv.finsetCongr_apply, Equiv.finsetCongr_apply, prop_combo]
    exact ⟨r,t,(map_subset _ _).mp hp,(map_subset _ _).mp hq,
      (Finset.disjoint_map _).mp d,rfl⟩
  · intro h
    change {n | a n} ∈ cells F at h
    obtain ⟨p,q,hp,hq,d,e⟩ := h
    exact ⟨_,_,(map_subset _ _).mpr hp,(map_subset _ _).mpr hq,
      (Finset.disjoint_map _).mpr d,(prop_combo p q).trans (congrArg Set.Mem e)⟩

theorem prop_free (F : Set (Set ℕ)) : Free (B := Prop) (propFamily F) ↔ IsIndependentFamily F := by
  unfold Free
  rw [prop_cells]
  constructor
  · intro h p q hp hq d
    have inf := (prop_infinite (s := cell p q)).mp (h _ ⟨p,q,hp,hq,d,rfl⟩)
    exact le_antisymm (mk_set_le _) (mk_nat.trans_le (aleph0_le_mk_iff.mpr inf.to_subtype))
  intro h a ha
  change {n | a n} ∈ cells F at ha
  obtain ⟨p,q,hp,hq,d,e⟩ := ha
  rw [← show (cell p q).Mem = a from congrArg Set.Mem e]
  exact prop_infinite.mpr (h.infinite_inter_compl hp hq d)

theorem prop_max (F : Set (Set ℕ)) :
    MaxIndependent (B := Prop) (propFamily F) ↔ Maximal IsIndependentFamily F := by
  classical
  have split (a s : Set ℕ) : splits (B := Prop) a.Mem s.Mem ↔ R0.Splits s a := by
    have e := splits_check (B := Prop) a s
    rw [prop_check,prop_check,Prop.top_eq_true,eq_iff_iff,iff_true] at e
    exact e
  unfold MaxIndependent
  rw [prop_free,prop_cells]
  simp only [iInf_Prop_eq,Prop.bot_eq_false,eq_iff_iff,iff_false]
  constructor
  · rintro ⟨free,maximal⟩
    refine ⟨free,fun G indep sub s hs => ?_⟩
    by_contra miss
    apply maximal s.Mem
    intro a ha
    change {n | a n} ∈ cells F at ha
    obtain ⟨p,q,hp,hq,d,e⟩ := ha
    rw [← show (cell p q).Mem = a from congrArg Set.Mem e, split]
    have ns : s ∉ p := fun h => miss (hp h)
    have nt : s ∉ q := fun h => miss (hq h)
    have left := indep.infinite_inter_compl
      (A := insert s p) (B := q) (by simpa using insert_subset hs (hp.trans sub))
      (hq.trans sub) (Finset.disjoint_insert_left.mpr ⟨nt,d⟩)
    have right := indep.infinite_inter_compl
      (A := p) (B := insert s q) (hp.trans sub) (by simpa using insert_subset hs (hq.trans sub))
      (Finset.disjoint_insert_right.mpr ⟨ns,d⟩)
    constructor
    · apply left.mono
      exact fun n h => ⟨⟨mem_iInter₂.mpr fun x hx =>
        mem_iInter₂.mp h.1 x (Finset.mem_insert_of_mem hx),h.2⟩,
        mem_iInter₂.mp h.1 s (Finset.mem_insert_self _ _)⟩
    apply right.mono
    exact fun n h => ⟨⟨h.1,mem_iInter₂.mpr fun x hx =>
      mem_iInter₂.mp h.2 x (Finset.mem_insert_of_mem hx)⟩,
      mem_iInter₂.mp h.2 s (Finset.mem_insert_self _ _)⟩
  intro h
  refine ⟨h.prop,fun s all => ?_⟩
  obtain ⟨a,ha,miss⟩ := (cells_unreaped h).2 {n | s n}
  exact miss ((split a {n | s n}).mp (all a.Mem ha))

end Independent

end InfinitaryCombinatorics.Forcing
