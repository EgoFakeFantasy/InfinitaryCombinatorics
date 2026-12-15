import InfinitaryCombinatorics.PCF.UniformPacketCut

/-!
# Simultaneous lower cuts on a single sequence of levels

The diagonal thinning uses only the countability of the actual packet
support. The horizontal ideal is unchanged and is not assumed to be
countably complete.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ χ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)} {F : ℕ → Set I}
  {p : I → ℕ → I} {U : Ideal I} {R : Set ℕ}

/-- Simultaneously meet countably many dense demands modulo bounded
sets of levels. No closure of a demand under thinning is required. -/
theorem packet_fusion (hr : IsCofinal R) (P : ℕ → Set ℕ → Prop)
    (hd : ∀ m, ∀ S ⊆ R, IsCofinal S → ∃ T ⊆ S, IsCofinal T ∧ P m T) :
    ∃ S ⊆ R, IsCofinal S ∧ ∀ m, ∃ T, P m T ∧ ∃ l : ℕ, ∀ n ≥ l, n ∈ S → n ∈ T := by
  classical
  let X := {S : Set ℕ // S ⊆ R ∧ IsCofinal S}
  have step (m : ℕ) (S : X) : ∃ T : X, T.val ⊆ S.val ∧ P m T.val := by
    obtain ⟨T,hT,ht,hp⟩ := hd m S.val S.property.1 S.property.2
    exact ⟨⟨T,hT.trans S.property.1,ht⟩,hT,hp⟩
  choose f hf hg using step
  let A : ℕ → X := Nat.rec (motive := fun _ => X) ⟨R,Subset.rfl,hr⟩ f
  have ha : Antitone fun m => (A m).val := antitone_nat_of_succ_le fun m => hf m (A m)
  choose z hz hl using fun m => (A m).property.2 m
  refine ⟨range z,?_,fun m => ⟨z m,mem_range_self _,hl m⟩,fun m => ?_⟩
  · rintro _ ⟨m,rfl⟩
    exact (A m).property.1 (hz m)
  obtain ⟨t,ht⟩ := ((finite_lt_nat (m+1)).image z).exists_le
  refine ⟨(A (m+1)).val,hg m (A m),t+1,?_⟩
  rintro _ hle ⟨l,rfl⟩
  have hb : m+1 ≤ l := le_of_not_gt fun hn =>
    hle.not_gt (Nat.lt_succ_of_le (ht _ ⟨l,hn,rfl⟩))
  exact ha hb (hz l)

/-- One set of levels now works for every lower bound. As before,
the finite time at a site may depend on the lower bound. -/
def UniformPacketCut (k : I → Cardinal.{u}) (p : I → ℕ → I)
    (U : Ideal I) (R : Set ℕ) (χ : Cardinal.{u}) : Prop :=
  RecurrentPacket k p U R χ ∧ ∀ ξ < χ, U.Eventually fun i =>
    ∃ m : ℕ, ∀ n ≥ m, n ∈ R → ξ < rowArray k (packetCoord p i n)

theorem FinitePacketMap.uniform (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ)) :
    ∃ R χ, PersistentPacket k F R χ τ ∧ UniformPacketCut k p U R χ := by
  classical
  obtain ⟨R,χ,hR,hr,hd⟩ := h.recurrent hk hp hw hB hu hc ht
  let A := {x ∈ packetIndex F R | rowArray k x < χ}
  have hlim := hR.factorLimit hk
  have ha (ξ) (hξ : ξ < χ) : ∃ x ∈ A, ξ < rowArray k x := by
    obtain ⟨x,hx,hl⟩ := hlim.2 ξ hξ
    exact ⟨x.val,⟨x.property,hl⟩,hx⟩
  obtain ⟨x,hx,_⟩ := ha 0 hR.2.1
  letI : Nonempty A := ⟨⟨x,hx⟩⟩
  have hct : A.Countable := (packetIndex_countable h.finite R).mono inter_subset_left
  letI := hct.to_subtype
  obtain ⟨e,he⟩ := exists_surjective_nat A
  let P (l : ℕ) (T : Set ℕ) := U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ T →
    rowArray k (e l).val < rowArray k (packetCoord p i n)
  obtain ⟨S,hs,hS,hsel⟩ := packet_fusion hr.1 P (fun l => hd _ (e l).property.2)
  refine ⟨S,χ,⟨hS,hR.2.1,fun T hT => hR.2.2 T (hT.trans hs)⟩,
    ⟨hS,fun T hT => hr.2 T (hT.trans hs)⟩,fun ξ hξ => ?_⟩
  obtain ⟨y,hy,hxy⟩ := ha ξ hξ
  obtain ⟨l,hl⟩ := he ⟨y,hy⟩
  obtain ⟨T,hT,t,ht'⟩ := hsel l
  unfold P at hT
  rw [hl] at hT
  apply U.eventually_mono hT
  rintro i ⟨m,hm⟩
  exact ⟨max t m,fun n hn hmem => hxy.trans
    (hm n (max_le_iff.mp hn).2 (ht' n (max_le_iff.mp hn).1 hmem))⟩

/-- Every common cofinal thinning gives a proper, preassigned
two-stage ideal converging to the same cut. -/
theorem UniformPacketCut.limit (h : UniformPacketCut k p U R χ)
    (hu : U.IsProper) {S : Set ℕ} (hs : S ⊆ R) (hS : IsCofinal S) :
    let H := fun i => {n ∈ S | rowArray k (packetCoord p i n) < χ}
    let J := rowTailIdeal U (packetCoord p) H
    J.IsProper ∧ J.Eventually (fun x => rowArray k x < χ) ∧
      ∀ ξ < χ, J.Eventually fun x => ξ < rowArray k x := by
  refine ⟨rowTailIdeal_proper hu (h.1.2 S hs hS),rowTailIdeal_eventually.mpr
    (U.eventually_of_forall fun _ => ⟨0,fun _ _ hmem => hmem.2⟩),fun ξ hξ => ?_⟩
  apply rowTailIdeal_eventually.mpr
  apply U.eventually_mono (h.2 _ hξ)
  rintro i ⟨m,hm⟩
  exact ⟨m,fun n hn hv => hm n hn (hs hv.1)⟩

end InfinitaryCombinatorics.PCF
