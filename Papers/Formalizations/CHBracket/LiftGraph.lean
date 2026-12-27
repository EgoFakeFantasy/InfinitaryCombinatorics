import Formalizations.CHBracket.ReadSignal

/-!
# Lifting a closed incidence between a ground label and the selector

Each finite approximation uses the actual ground reading and the
first raw tail output. A countable meet is taken only through the
first ultrapower.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]
open Forcing.Boolean Family Plan

variable [M.Prepared] [M.Basic] [M.Signals] [M.ClosedEvents]

theorem lift_graph {r : M.Star} {v : Signal (B κ)} {a : P κ} {J : A (Stage κ) → Z}
    (K : Coordinates M.Later) (read : ReadsSignal a v J) (eq : r.base = a)
    {F : Set (X × Z)} (cl : IsClosed F) (ok : ∀ x y, ((r.tail x).f y ⊥,J x) ∈ F) :
    cone r ≤ M.H (fun i => meetsGraph v (M.selector K i) F) := by
  subst a
  let w (n : ℕ) (i) := touchPair v (M.selector K i) F n
  refine le_trans (b := M.H (fun i => ⨅ n, w n i)) ?_
    (M.respects (Eventually.of_forall fun _ => touches_pair cl))
  rw [M.inf_lift w (fun n => ClosedEvents.pair v F n (M.selector_good K))]
  refine le_iInf fun n => cone_le_of_dense fun t l => ?_
  let x : A (Stage κ) := default
  let y : A M.Later := default
  let z := (t.tail x).f y ⊥
  let b := J (pull (base_mono l) x)
  have mem : (z,b) ∈ F := by
    have k := ok (pull (base_mono l) x) (liftAddr l x y)
    rw [liftAddr,apply_pull] at k
    exact k
  have near : ∀ᶠ p : A (Stage κ) × A M.Later in 𝓝 (x,y),
      Agree n z ((t.tail p.1).f p.2 ⊥) ∧ Close n b (J (pull (base_mono l) p.1)) :=
    ((((continuous_apply ⊥).comp t.cont).tendsto (x,y)).eventually (Agree.nhds z n)).and
      (((read.cont.comp ((tri_pull (base_mono l)).cont.comp continuous_fst)).tendsto
        (x,y)).eventually (Close.nhds b n))
  obtain ⟨q,k,h⟩ := box_at t near
  have top (u v) : Agree n z ((q.tail u).f v ⊥) := by
    have e : Agree n z ((t.tail (pull (base_mono k) u)).f (liftAddr k u v) ⊥) := (h u v).1
    rwa [liftAddr,apply_pull] at e
  have bot : cone q.base ≤ nearZ v b n :=
    read.near ((base_mono k).trans (base_mono l)) _ _ fun u => by
      rw [pull_comp (base_mono k) (base_mono l)]; exact (h u default).2
  have le : cone q ≤ M.H (fun _ => nearZ v b n) := by
    rw [M.constant_event,M.base_iff]
    exact bot
  refine ⟨q,k,(M.lift_and (M.local_selector K _ _ _ top) le).trans
    (M.respects (Eventually.of_forall fun i => le_solid fun o d => ?_))⟩
  obtain ⟨u,t⟩ := (o.inf _ _).mp d
  exact ⟨_,mem,(nearX_iff _ _ _ _).mp u,(nearZ_iff _ _ _ _).mp t⟩

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
