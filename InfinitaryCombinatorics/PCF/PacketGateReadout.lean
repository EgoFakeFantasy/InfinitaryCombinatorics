import InfinitaryCombinatorics.PCF.PacketBlockGate

/-!
# The same replacement-terminal label on the joint law and the graph
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {B : Cardinal.{u} → Set (I × ℕ)}
  {p : I → ℕ → I} {F : ℕ → Set I} {T : Set I}
  {U : Ideal I} {D : Ideal ℕ} {W : Ideal (I × ℕ)} {χ τ : Cardinal.{u}}

/-- Choose the terminal readout and, in the mismatch case, a
generator witnessing the same finite-block obstruction, *before*
the extra readouts and tests are given. -/
def GateRealization (k : I → Cardinal.{u}) (B : Cardinal.{u} → Set (I × ℕ))
    (F : ℕ → Set I) (p : I → ℕ → I) (T : Set I) (τ : Cardinal.{u})
    (W : Ideal (I × ℕ)) : Prop :=
  ∃ (ν : Cardinal.{u}) (S : Set (I × ℕ)), W.Eventually S ∧
    HasTrueCofinality
      (frame (fun z => Order.succ (omegaStep (k (p z.1 z.2)))) W) (length ν) ∧
    (ν ≠ τ →
      (∀ z ∈ S, ¬ (packetCoord p z.1 z.2 ∈ B (min ν τ) ↔ (p z.1 z.2,0) ∈ B (min ν τ))) ∧
      ∀ i, ∃ m : ℕ, ∀ z ∈ S, omegaStep (k (p z.1 z.2)) = omegaStep (k i) → z.2 < m) ∧
    ∀ (J : Type u), #J ≤ #T →
      ∀ (Z : J → Set (I × ℕ)), (∀ j, W.Eventually (Z j)) →
      ∀ d : J → I × ℕ → I × ℕ,
      ∃ (g : I → ℕ) (V : Ideal I), PacketReadouts k F p τ W d Z V g ∧
        V.Eventually (fun i => i ∈ T ∧ (i,g i) ∈ S) ∧
        (∀ Y : Set I, V.Eventually Y → #T ≤ #Y) ∧
        HasTrueCofinality
          (frame (fun i => Order.succ (omegaStep (k (p i (g i))))) V) (length ν)

theorem CoupledPacket.gate (h : CoupledPacket k F p U D χ τ W)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) (hB : JechSystem (rowArray k) B)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hT : ℵ₀ ≤ #T) (he : U.Eventually T) (hm : ∀ S : Set I, U.Eventually S → #T ≤ #S) :
    GateRealization k B F p T τ W := by
  classical
  let q (z : I × ℕ) : I × ℕ := (p z.1 z.2,0)
  have hr := rowArray_regular hk
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed (fun z => hr (q z)) h.ultra
  have hs : ∃ S : Set (I × ℕ), W.Eventually S ∧ (ν ≠ τ →
      (∀ z ∈ S, ¬ (packetCoord p z.1 z.2 ∈ B (min ν τ) ↔ (p z.1 z.2,0) ∈ B (min ν τ))) ∧
      ∀ i, ∃ m : ℕ, ∀ z ∈ S, omegaStep (k (p z.1 z.2)) = omegaStep (k i) → z.2 < m) := by
    by_cases hne : ν = τ
    · exact ⟨univ,W.eventually_of_forall fun _ => trivial,fun hh => (hh hne).elim⟩
    obtain ⟨S,hS,hs'⟩ := hB.block_mismatch hk hp hw h.ultra (rowArray_progressive hk hp)
      (fun z => p z.1 z.2) Prod.snd h.target hν hne
    exact ⟨S,hS,fun _ => hs'⟩
  obtain ⟨S,hS,hs'⟩ := hs
  refine ⟨ν,S,hS,hν,hs',?_⟩
  intro J hj Z hz d
  let z' : Option J → Set (I × ℕ) := fun j => j.elim S Z
  let d' : Option J → I × ℕ → I × ℕ := fun j => j.elim q d
  have hz' : ∀ j, W.Eventually (z' j)
    | none => hS
    | some j => hz j
  have hj' : #(Option J) ≤ #T :=
    mk_option.trans_le ((add_le_add hj le_rfl).trans_eq (add_one_eq hT))
  obtain ⟨g,V,hg,hv,hsize⟩ := h.readouts hk hp hB hu ht hT he hm hS hj' hz' d'
  exact ⟨g,V,⟨hg.packet,fun j => hg.keep (some j),fun j => hg.readout (some j)⟩,
    hv,hsize,(hg.readout none ν).mp hν⟩

end InfinitaryCombinatorics.PCF
