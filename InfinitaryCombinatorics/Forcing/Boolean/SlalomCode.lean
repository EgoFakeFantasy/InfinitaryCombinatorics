import InfinitaryCombinatorics.Forcing.Boolean.SlotMatrix

/-! Recover the entire internal relation from its locally repaired rows.
At a point, a finite slot need not coincide with a single ground slot. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

variable {h : ℕ → ℕ}

theorem Point.slot_member (U : Point B) (x : Name B) {n : ℕ} (j : NatSlot h n)
    (e : U.holds (slotEvent h x n j)) (a : ℕ) : U.holds (rows x n a) ↔ a ∈ j.val := by
  have hx := (U.eq _ _).mpr e
  change U.proj (fiber x n) = U.proj (finiteSet j.val) at hx
  rw [← U.finiteSet_mem,← hx,U.fiber_spec _ _ _ (U.num_mem _)]
  exact entry_reads _ _ _ U

theorem Point.relation_eq (U : Point B) (x y : Name B)
    (hx : U.model.IsSetRelationOn U.pairs (U.proj x) (U.proj naturals))
    (hy : U.model.IsSetRelationOn U.pairs (U.proj y) (U.proj naturals))
    {p : B} (hp : U.holds p)
    (agree : ∀ n m, ∀ V : Point B, V.holds p → (V.holds (rows x n m) ↔ V.holds (rows y n m))) :
    U.proj x = U.proj y := by
  let q (a b : Name B) := (entry a b x ⇨ entry a b y) ⊓ (entry a b y ⇨ entry a b x)
  let R := fun (V : Point B) a b => V.model.PairMember V.pairs a b (V.proj x) ↔
    V.model.PairMember V.pairs a b (V.proj y)
  have read := Reads.allOf num (p := fun a => ⨅ m, q a (num m))
    (R := fun V a => ∀ b, V.model.mem b (V.proj naturals) → R V a b)
    fun a => Reads.allOf num (p := q a) (R := fun V b => R V (V.proj a) b) (by
      intro b V
      unfold q R
      rw [V.inf,V.imp,V.imp,entry_reads,entry_reads]
      exact iff_iff_implies_and_implies.symm)
  have same := (read U).mp (U.mono hp (le_iInf fun n => le_iInf fun m => le_of_points
    fun V hv => by
      unfold q
      rw [V.inf,V.imp,V.imp]
      exact (iff_iff_implies_and_implies.mp (agree n m V hv))))
  apply Structure.IsSetRelation.eq_of_pairMember_iff U.extensional hx.1 hy.1
  intro a b
  exact ⟨fun e => (same a (hx.2 a b e).1 b (hx.2 a b e).2).mp e,
    fun e => (same a (hy.2 a b e).1 b (hy.2 a b e).2).mpr e⟩

theorem Point.slalom_eq (U : Point B) (s : Name B)
    (hs : Slalom_d U.pairs (U.proj naturals) (U.proj (width h)) (U.proj s)) :
    U.proj s = U.proj (graph (slotMatrix (repairSlots h s))) := by
  let v := repairSlots h s
  let t := graph (slotMatrix v)
  apply U.relation_eq _ _ hs.1 (U.graph_on _) ((slot_reads h s U).mpr hs)
  intro n m V hp
  have he (W : Point B) (hw : W.holds (slotRegion h s)) (j : NatSlot h n) (hj : W.holds (v n j)) :
      W.holds (rows s n m) ↔ W.holds (rows t n m) := by
    have q : W.holds (slotEvent h s n j) := by
      simpa [v,repairSlots,hw] using hj
    have r := W.mono hj (slot_le (repair_valid h s) n j)
    exact (W.slot_member s j q m).trans (W.slot_member t j r m).symm
  have all : V.holds (⨆ j, v n j) := ((repair_valid h s).1 n).symm ▸ V.top
  have eq : V.holds ((rows s n m ⇨ rows t n m) ⊓ (rows t n m ⇨ rows s n m)) := by
    apply V.mono ((V.inf _ _).mpr ⟨hp,all⟩)
    rw [inf_iSup_eq]
    refine iSup_le fun j => le_of_points fun W hw => ?_
    rw [W.inf] at hw
    rw [W.inf,W.imp,W.imp]
    exact iff_iff_implies_and_implies.mp (he W hw.1 j hw.2)
  rw [V.inf,V.imp,V.imp] at eq
  exact iff_iff_implies_and_implies.mpr eq

def slalomCode (h : ℕ → ℕ) : FullCode B (fun v : ∀ n, NatSlot h n → B => PartitionName v) where
  obj U := Slalom_d U.pairs (U.proj naturals) (U.proj (width h))
  region := slotRegion h
  read := slot_reads h
  encode v := graph (slotMatrix v)
  valid U _ hv := U.slot_valid hv
  repair := repairSlots h
  total := repair_valid h
  recover U s hs := U.slalom_eq s hs

end InfinitaryCombinatorics.Forcing.Boolean
