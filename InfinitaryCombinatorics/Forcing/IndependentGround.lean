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

theorem prop_cells (F : Set (Set ℕ)) : Cells (B := Prop) F = cells F := by
  have e (p q : Finset (Set ℕ)) : combo (B := Prop) p q = cell p q := by
    funext n
    unfold combo
    simp only [iInf_Prop_eq]
    exact propext ⟨fun h => ⟨mem_iInter₂.mpr h.1,mem_iInter₂.mpr h.2⟩,
      fun h => ⟨mem_iInter₂.mp h.1,mem_iInter₂.mp h.2⟩⟩
  simp only [Cells,cells,e]
  rfl

theorem prop_free (F : Set (Set ℕ)) : Free (B := Prop) F ↔ IsIndependentFamily F := by
  unfold Free
  rw [prop_cells]
  constructor
  · intro h p q hp hq d
    have inf := prop_infinite.mp (h _ ⟨p,q,hp,hq,d,rfl⟩)
    exact le_antisymm (mk_set_le _) (mk_nat.trans_le (aleph0_le_mk_iff.mpr inf.to_subtype))
  rintro h _ ⟨p,q,hp,hq,d,rfl⟩
  exact prop_infinite.mpr (h.infinite_inter_compl hp hq d)

theorem prop_max (F : Set (Set ℕ)) :
    MaxIndependent (B := Prop) F ↔ Maximal IsIndependentFamily F := by
  classical
  have split (a s : Set ℕ) : splits (B := Prop) a s ↔ R0.Splits s a := by
    have e := splits_check (B := Prop) a s
    rw [prop_check,prop_check,Prop.top_eq_true,eq_iff_iff,iff_true] at e
    exact e
  unfold MaxIndependent
  rw [prop_free,prop_cells]
  simp only [iInf_Prop_eq,Prop.bot_eq_false,eq_iff_iff,iff_false,split]
  constructor
  · rintro ⟨free,maximal⟩
    refine ⟨free,fun G indep sub s hs => ?_⟩
    by_contra miss
    apply maximal s
    rintro _ ⟨p,q,hp,hq,d,rfl⟩
    have ns : s ∉ p := fun h => miss (hp h)
    have nt : s ∉ q := fun h => miss (hq h)
    have left := indep.infinite_inter_compl
      (A := insert s p) (B := q) (by simpa using insert_subset hs (hp.trans sub))
      (hq.trans sub) (Finset.disjoint_insert_left.mpr ⟨nt,d⟩)
    have right := indep.infinite_inter_compl
      (A := p) (B := insert s q) (hp.trans sub) (by simpa using insert_subset hs (hq.trans sub))
      (Finset.disjoint_insert_right.mpr ⟨ns,d⟩)
    constructor
    · refine left.mono fun n h => ⟨⟨mem_iInter₂.mpr fun x hx =>
        mem_iInter₂.mp h.1 x (Finset.mem_insert_of_mem hx),h.2⟩,
        mem_iInter₂.mp h.1 s (Finset.mem_insert_self _ _)⟩
    refine right.mono fun n h => ⟨⟨h.1,mem_iInter₂.mpr fun x hx =>
      mem_iInter₂.mp h.2 x (Finset.mem_insert_of_mem hx)⟩,
      mem_iInter₂.mp h.2 s (Finset.mem_insert_self _ _)⟩
  intro h
  refine ⟨h.prop,fun s all => ?_⟩
  obtain ⟨a,ha,miss⟩ := (cells_unreaped h).2 s
  exact miss (all a ha)

end Independent

end InfinitaryCombinatorics.Forcing
