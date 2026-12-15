import InfinitaryCombinatorics.PCF.GuardedProfile

/-!
# The measured height pushforward and its entire family of inner profiles
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
structure GuardedEdge (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (q : ℕ → ℕ)
    (G : ℕ → Set (Point δ)) (l : Point δ) (Z : Set ℕ) : Prop where
  labels : GuardedLabels k B R i τ q G
  packet : FiniteRowPacket k (R ∩ Iio i) τ G
  receiver : TailReceiver k i τ G l Z
  witnesses : ∃ W, GuardedReadout k B R i q G W
  test : ∀ W, GuardedReadout k B R i q G W →
    ∃ c : Point δ × ℕ → Cardinal.{u},
      (∀ x, HasTrueCofinality (frame (horizontalRow k 0) (W x)) (length (c x)) ∧
        c x ≤ τ ∧ (c x < τ → c x ∈ range (horizontalRow k 0))) ∧
      ∀ H, Ideal.IsUltrafilterDual H → H.Eventually (packetIndex G univ) →
        HasTrueCofinality (frame (rowArray k) H) (length τ) →
        CutLaw R i (H.fubini W) ∧
        HasTrueCofinality (frame (horizontalRow k 0) (H.fubini W)) (length τ) ∧
        HasTrueCofinality (frame c H) (length τ)

theorem GuardedEdge.lift (h : GuardedEdge k B R i τ q G l Z)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    {J : Ideal ℕ} (hd : J.IsUltrafilterDual) (he : J.Eventually Z)
    (htail : ∀ m, J.Eventually fun n => m ≤ n) :
    ∃ H : Ideal (Point δ × ℕ), H.IsUltrafilterDual ∧
      (∀ S : Set ℕ, H.Eventually (packetIndex G S) ↔ J.Eventually S) ∧
      H.Eventually (fun p => rowArray k p < k l) ∧
      (∀ ξ < k l, H.Eventually (fun p => ξ < rowArray k p)) ∧
      HasTrueCofinality (frame (rowArray k) H) (length τ) ∧
      ∀ W, GuardedReadout k B R i q G W → CutLaw R i (H.fubini W) ∧
        HasTrueCofinality (frame (horizontalRow k 0) (H.fubini W)) (length τ) := by
  obtain ⟨H,hH,hpush,hlo,hhi,hv⟩ :=
    h.receiver.persistent.lift_ultra h.packet hk hp hd he htail
  refine ⟨H,hH,hpush,hlo,hhi,hv,fun W hW => ?_⟩
  obtain ⟨c,_,hc⟩ := h.test W hW
  obtain ⟨ha,hb,_⟩ := hc H hH ((hpush univ).mpr (J.eventually_of_forall fun _ => trivial)) hv
  exact ⟨ha,hb⟩

end InfinitaryCombinatorics.PCF
