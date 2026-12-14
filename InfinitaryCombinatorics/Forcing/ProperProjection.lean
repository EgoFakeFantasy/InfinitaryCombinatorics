import InfinitaryCombinatorics.Forcing.RelativeCover

/-! Properness descends along arbitrary complete embeddings. In the
other direction, countable reading over the base suffices. -/
namespace InfinitaryCombinatorics.Forcing
open Set

variable {P Q X : Type} [Preorder P] [Preorder Q]
  {e : CompleteLatticeHom (Completion P) (Completion Q)}

theorem PreservesStationary.descend (pres : PreservesStationary Q X)
    (inj : Function.Injective e) : PreservesStationary P X := by
  apply preservesStationary_iff_value.mpr
  intro S stat v hv
  have ok : PartitionName (fun i x => e (v i x)) :=
    ⟨fun i => (map_iSup e _).symm.trans ((congrArg e (hv.1 i)).trans (map_top e)),
      fun i x y h => (map_inf e _ _).symm.trans
        ((congrArg e (hv.2 i x y h)).trans (map_bot e))⟩
  apply inj
  simpa only [event,map_iSup,map_iInf,map_top] using
    (preservesStationary_iff_value.mp pres S stat _ ok)

theorem CountableReading.stationary (read : CountableReading e)
    (pres : PreservesStationary P X) : PreservesStationary Q X := by
  intro S stat v hv q
  obtain ⟨x,_⟩ := hv.possible (cone_pos q) (∅,0)
  haveI : Nonempty X := ⟨x⟩
  obtain ⟨w,hw,cover⟩ := read hv
  let code (j : Finset X × ℕ) := ((j.1,j.2.unpair.1),j.2.unpair.2)
  have ok : PartitionName (w ∘ code) :=
    ⟨fun j => hw.1 (code j),fun j => hw.2 (code j)⟩
  have total := preservesStationary_iff_value.mp pres S stat _ ok
  have below : cone q ≤ e (⨆ A : S, ⨅ s : Finset X, ⨅ _ : (s : Set X) ⊆ A.val,
      ⨅ n, event ((w ∘ code) (s,n)) (· ∈ A.val)) := by
    rw [total,map_top]
    exact le_top
  rw [map_iSup] at below
  obtain ⟨r,l,A,h⟩ := cone_le_iSup_iff.mp below q le_rfl
  refine ⟨r,l,A.val,A.property,fun s hs n => ?_⟩
  apply le_trans h
  apply le_trans _ (event_of_reading hv hw cover (s,n) (· ∈ A.val))
  apply OrderHomClass.mono e
  refine le_iInf fun k => (iInf_le _ s).trans ((iInf_le _ hs).trans ?_)
  exact iInf_le_of_le (Nat.pair n k) (by simp [code])

theorem ProperOnClub.of_embedding (proper : ProperOnClub Q)
    (inj : Function.Injective e) : ProperOnClub P :=
  properOnClub_of_stationary (proper.preserves_stationary.descend inj)

theorem CountableReading.proper (read : CountableReading e)
    (proper : ProperOnClub P) : ProperOnClub Q :=
  properOnClub_of_stationary (read.stationary proper.preserves_stationary)

theorem IsProjection.proper_iff {π : Q → P} (proj : IsProjection π)
    (linked : SigmaLinkedOver π) : ProperOnClub Q ↔ ProperOnClub P := by
  have read : CountableReading proj.embed := by
    intro I X _ v hv
    exact linked.read proj hv
  exact ⟨fun h => h.of_embedding proj.injective,read.proper⟩

theorem SigmaLinked.proper_product_iff [Nonempty Q] (linked : SigmaLinked Q) :
    ProperOnClub (P × Q) ↔ ProperOnClub P :=
  (Product.fst P Q).proper_iff linked.over_fst


end InfinitaryCombinatorics.Forcing
