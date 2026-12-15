import InfinitaryCombinatorics.PCF.MaximumFloorEdge

/-!
# A universal bound before the guarded schedule or the arbitrary free height law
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
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
  {y' : Point δ × ℕ → Point δ} {α β ρ : Point δ}
structure BoundedGuardedEdge (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ)) (i : Point δ)
    (τ : Cardinal.{u}) (β : Point δ) (q : ℕ → ℕ) (G : ℕ → Set (Point δ))
    (l : Point δ) (Z : Set ℕ) : Prop extends GuardedEdge k B R i τ q G l Z where
  names : ∀ W, GuardedReadout k B R i q G W → ∃ y,
    GuardedNames k B R i τ G W y ∧ ∀ H : Ideal (Point δ × ℕ), H.IsUltrafilterDual →
      H.Eventually (packetIndex G univ) →
      (∀ ξ < k l, H.Eventually fun x => ξ < rowArray k x) →
      HasTrueCofinality (frame (rowArray k) H) (length τ) →
      ∃ α, JointFloorCuts k μ B R i τ l α β (H.pushforward y)

theorem GuardedEdge.bound (h : GuardedEdge k B R i τ q G l Z)
    (hm : LastFloorCut k μ B R i τ β)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hB : JechSystem (rowArray k) B) (hq : FloorSchedule q)
    (hn : ¬ OnOneFloor k B R i τ) :
    BoundedGuardedEdge k μ B R i τ β q G l Z := by
  refine ⟨h,fun W hW => ?_⟩
  obtain ⟨y,hy⟩ := h.names (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j)) hB hq hn hW
  exact ⟨y,hy,fun _ hH hs ha ht => hy.joint h hW hm hu hk hc hg he hH hs ha ht⟩


theorem BoundedGuardedEdge.joint_lift (h : BoundedGuardedEdge k μ B R i τ β q G l Z)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    {J : Ideal ℕ} (hd : J.IsUltrafilterDual) (he : J.Eventually Z)
    (htail : ∀ m, J.Eventually fun n => m ≤ n) :
    ∃ H : Ideal (Point δ × ℕ), H.IsUltrafilterDual ∧
      (∀ S : Set ℕ, H.Eventually (packetIndex G S) ↔ J.Eventually S) ∧
      H.Eventually (fun x => rowArray k x < k l) ∧
      (∀ ξ < k l, H.Eventually fun x => ξ < rowArray k x) ∧
      HasTrueCofinality (frame (rowArray k) H) (length τ) ∧
      ∀ W, GuardedReadout k B R i q G W → CutLaw R i (H.fubini W) ∧
        HasTrueCofinality (frame (horizontalRow k 0) (H.fubini W)) (length τ) ∧
        ∃ y α, GuardedNames k B R i τ G W y ∧
          JointFloorCuts k μ B R i τ l α β (H.pushforward y) := by
  obtain ⟨H,hH,hp',hl,hh,hv,hj⟩ := h.toGuardedEdge.lift hk hp hd he htail
  refine ⟨H,hH,hp',hl,hh,hv,fun W hW => ?_⟩
  obtain ⟨y,hy,ht⟩ := h.names W hW
  obtain ⟨α,hα⟩ := ht H hH ((hp' univ).mpr (J.eventually_of_forall fun _ => trivial)) hh hv
  exact ⟨(hj W hW).1,(hj W hW).2,y,α,hy,hα⟩

end InfinitaryCombinatorics.PCF
