import Formalizations.CHBracket.PrepareBlock

/-!
# Ground data for the uncountable diagonal selection

A vertex is a ground mixture of ordinals below the critical point.
The relation to an earlier vertex is required on the intersection
of each pair of pieces, including pieces read at different stages.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]

open HistoryBlock Family
variable {M} {η : OmegaOne}

abbrev Vertex (a : P κ) := Block a (Prod.fst : P κ × Stage κ → P κ)

structure Game (M : MeasureAt κ) [OrderBot (Stage κ)] where
  p : M.Star
  K : Coordinates M.Later
  b : Stage κ → Stage κ → B κ
  target : OmegaOne → Stage κ → B κ
  palette : Palette p K (M.twice b)
  dense : ∀ j, ∀ d ≤ p.base, ∃ q : M.Star, q.base ≤ d ∧ q ≤ p ∧ cone q ≤ M.H (target j)

namespace Game
variable (G : Game M)

abbrev V := Vertex (κ := κ) G.p.base
abbrev Post := Mix G.p.base M.Pay
abbrev Pre := Draft G.p.base M.Pay

def pair := Edges G.p G.K G.b

def starts (j : OmegaOne) (q : M.Star) := q ≤ G.p ∧ cone q ≤ M.H (G.target j)

theorem starts_down (j) (q r) (l : r ≤ q) (h : G.starts j q) : G.starts j r :=
  ⟨l.trans h.1,(cone_mono l).trans h.2⟩

def holdsRow (v : G.V) (t : M.Star) :=
  ∃ x ∈ v.parts, t.base ≤ x.1 ∧ cone t ≤ M.H (G.pair x.2)

def answersAll (v : G.V) (W : G.Post) := ∀ t ∈ W.parts, G.holdsRow v t

def attained (j : OmegaOne) (v : G.V) :=
  ∀ x ∈ v.parts, cone x.1 ≤ active G.p x.2 ∧ cone x.1 ≤ G.target j x.2

def linked (v w : G.V) :=
  ∀ x ∈ v.parts, ∀ y ∈ w.parts, x.2 < y.2 ∧ cone x.1 ⊓ cone y.1 ≤ G.pair x.2 y.2

def eligible (W : G.Pre) (i : Stage κ) :=
  ∀ t ∈ W.parts, active G.p i ⊓ cone t.1.base ≤ certified (Offers t.1 t.2 (M.H (G.pair i)))

theorem lots {j : OmegaOne} {H : Past η G.Post} {W : G.Pre}
    (h : Ready j H (G.starts j) W) : ∀ᶠ i in M.U, G.eligible W i := by
  have u := M.meet (M.block_small W) (P := fun t i =>
    active G.p i ⊓ cone t.val.1.base ≤
      certified (Offers t.val.1 t.val.2 (M.H (G.pair i)))) fun t =>
    G.palette.add (h _ t.property).1.1 t.val.2
  exact u.mono fun _ e t m => e ⟨t,m⟩

theorem advance {j : OmegaOne} {H : Past η G.Post} {W : G.Pre}
    (h : Ready j H (G.starts j) W) {v : G.V} (a : G.attained η v)
    (e : ∀ x ∈ v.parts, G.eligible W x.2) :
    ∃ T : G.Post, G.answersAll v T ∧
      ∀ r ∈ T.parts, G.starts j r ∧ StageOK j H r True := by
  let ok := fun t : M.Star => G.holdsRow v t ∧ G.starts j t ∧ StageOK j H t True
  have dense : Block.DenseAt G.p.base (fun t : M.Star => t.base) ok := by
    intro b l
    obtain ⟨c,u,w,m,k⟩ := W.cover b l
    obtain ⟨d,f,x,hx,ds⟩ := v.cover c (u.trans l)
    have cert := (le_inf ((cone_mono ds).trans (a x hx).1) (cone_mono (f.trans k))).trans
      (e _ hx w m)
    obtain ⟨r,rd,t,rt,hit⟩ := certified_iff.mp cert d le_rfl
    obtain ⟨z,zr,sub,demand⟩ := Offers.down rt hit
    obtain ⟨s,old,shield⟩ := h _ m
    exact ⟨z,zr.le.trans (rd.trans (f.trans u)),⟨x,hx,zr.le.trans (rd.trans ds),demand⟩,
      G.starts_down _ _ _ sub.sub s,old.advance shield sub⟩
  obtain ⟨T,u⟩ := Block.build dense
  exact ⟨T,fun t m => (u t m).1,fun t m => (u t m).2⟩

end Game
end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
