import InfinitaryCombinatorics.PCF.CutFiberLift

/-!
# Compressing the lifted source law to the actual two-coordinate carrier
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

def fiberTriangle (P : Point δ → Set (Ideal (Point δ))) (K : Ideal (CutFiber P)) :
    Ideal (Point δ × Point δ) := K.fubini fun x => x.law.pushforward fun j => (x.site,j)

theorem fiberTriangle.ultra (w : ClubPressure E P)
    {K : Ideal (CutFiber P)} (hK : K.IsUltrafilterDual) :
    (fiberTriangle P K).IsUltrafilterDual :=
  hK.fubini _ fun x => (x.cut w).ultra.pushforward _

theorem fiberTriangle.snd (P : Point δ → Set (Ideal (Point δ)))
    (K : Ideal (CutFiber P)) :
    (fiberTriangle P K).pushforward Prod.snd = K.fubini CutFiber.law := rfl

theorem fiberTriangle.fst (w : ClubPressure E P) (K : Ideal (CutFiber P)) :
    (fiberTriangle P K).pushforward Prod.fst = K.pushforward CutFiber.site := by
  refine Ideal.ext fun S => ⟨?_,?_⟩
  · intro hs
    refine K.subset_small hs fun x h hn => ?_
    exact (x.cut w).ultra.1 (x.law.subset_small hn fun _ _ => h)
  intro hs
  refine K.subset_small hs fun x hx => ?_
  by_contra hn
  exact hx (x.law.subset_small x.law.empty_small fun _ hh => hn hh)

theorem fiberTriangle.mono {L K : Ideal (CutFiber P)} (hl : L.Le K) :
    (fiberTriangle P L).Le (fiberTriangle P K) :=
  fun _ h => hl _ h

end InfinitaryCombinatorics.PCF
