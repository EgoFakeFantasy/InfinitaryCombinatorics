import InfinitaryCombinatorics.PCF.FiniteRowTrace
import InfinitaryCombinatorics.PCF.TailWitnesses

/-!
# One countable cut for all thinnings of a finite-row packet

Minimize the cutoff for *all* unbounded thinnings of one unbounded
set of heights. A single occurrence on one subsequence would not
allow the same cutoff to be retained. We use ≤ at the minimizing
step, then remove the finitely many levels where equality is possible.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ χ : Cardinal.{u}}
  {C : Set I} {F : ℕ → Set I} {R : Set ℕ}

theorem packetIndex_countable (h : ∀ n, (F n).Finite) (R : Set ℕ) :
    (packetIndex F R).Countable :=
  (Set.to_countable R).biUnion (fun n _ => ((h n).image (fun i => (i,n+1))).countable)

/-- All the tests below concern the same family of finite levels,
the same cofinal thinning, the same cut, and the same top label. -/
def PersistentPacket (k : I → Cardinal.{u}) (F : ℕ → Set I) (R : Set ℕ)
    (χ τ : Cardinal.{u}) : Prop :=
  IsCofinal R ∧ 0 < χ ∧ ∀ S ⊆ R, IsCofinal S → ∀ ξ < χ,
    OnSupport (rowArray k) (packetIndex F S ∩ {p | ξ < rowArray k p ∧ rowArray k p < χ}) τ

theorem FiniteRowPacket.persistent (h : FiniteRowPacket k C τ F)
    (hk : ∀ i, ℵ₀ ≤ k i) :
    ∃ R χ, PersistentPacket k F R χ τ := by
  let A := {η : Cardinal.{u} | ∃ T : Set ℕ, IsCofinal T ∧
    ∀ S ⊆ T, IsCofinal S → OnSupport (rowArray k)
      (packetIndex F S ∩ {p | rowArray k p ≤ η}) τ}
  have ht : τ ∈ A := by
    refine ⟨univ,fun n => ⟨n,trivial,le_rfl⟩,fun S _ hs => ?_⟩
    apply (h.2.2.2 S hs).mono
    intro p hp
    refine ⟨hp,?_⟩
    obtain ⟨n,_,j,hj,rfl⟩ := mem_iUnion₂.mp hp
    exact (h.2.1 n j hj).1.le
  obtain ⟨η,hη,hmin⟩ := Cardinal.lt_wf.has_min A ⟨τ,ht⟩
  obtain ⟨T,hT,hall⟩ := hη
  obtain ⟨p,hp,_⟩ := (hall T Subset.rfl hT).lower (rowArray_regular hk)
  have hpos : 0 < η := (aleph0_pos.trans_le (rowArray_regular hk p).aleph0_le).trans_le hp.2
  obtain ⟨m,hm⟩ := bounded_finStep_height η
  let R := T ∩ Ici m
  have hR : IsCofinal R := by
    intro n
    obtain ⟨s,hs,hns⟩ := hT (max n m)
    exact ⟨s,⟨hs,(max_le_iff.mp hns).2⟩,(max_le_iff.mp hns).1⟩
  refine ⟨R,η,hR,hpos,fun S hS hs ξ hξ => ?_⟩
  by_contra hn
  apply hmin ξ _ hξ
  refine ⟨S,hs,fun Q hQ hq => ?_⟩
  have ho := hall Q (hQ.trans (hS.trans inter_subset_left)) hq
  rcases ho.split {p | rowArray k p ≤ ξ} with hu | hu
  · exact hu.mono fun _ hp => ⟨hp.1.1,hp.2⟩
  exfalso
  apply hn
  apply hu.mono
  intro p hp
  refine ⟨packetIndex_mono F hQ hp.1.1,lt_of_not_ge hp.2,lt_of_le_of_ne hp.1.2 ?_⟩
  obtain ⟨n,hn,j,_,rfl⟩ := mem_iUnion₂.mp hp.1.1
  exact hm n (hS (hQ hn)).2 _

theorem PersistentPacket.factorLimit (h : PersistentPacket k F R χ τ)
    (hk : ∀ i, ℵ₀ ≤ k i) :
    FactorLimit (fun p : packetIndex F R => rowArray k p.val) χ := by
  refine ⟨h.2.1,fun ξ hξ => ?_⟩
  obtain ⟨p,hp,_⟩ := (h.2.2 R Subset.rfl h.1 ξ hξ).lower (rowArray_regular hk)
  exact ⟨⟨p,hp.1⟩,hp.2⟩

theorem PersistentPacket.cof (h : PersistentPacket k F R χ τ)
    (hf : ∀ n, (F n).Finite) (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) :
    χ.IsSingular ∧ χ.ord.cof = ℵ₀ := by
  have hl := h.factorLimit hk
  have hs := hl.singular (fun p => rowArray_regular hk p.val)
    (fun p => (mk_set_le _).trans_lt (rowArray_progressive hk hp p.val))
  exact ⟨hs,le_antisymm (hl.cof_le.trans
    (le_aleph0_iff_set_countable.mpr (packetIndex_countable hf R)))
    (isRegular_cof (isSuccLimit_ord hs.aleph0_le)).aleph0_le⟩

end InfinitaryCombinatorics.PCF
