import Formalizations.CHBracket.PrepareBlock
import Formalizations.CHBracket.BoundedOffers
import Formalizations.CHBracket.OfferTests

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

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]

open HistoryBlock Family
variable {M} {η : OmegaOne}

abbrev Vertex (a : P κ) := Block a (Prod.fst : P κ × Stage κ → P κ)

structure Game (M : Hull κ) [OrderBot (Stage κ)] [M.Prepared] [M.Replacements] [M.Levels] where
  p : M.Star
  K : Coordinates M.Later
  b : Stage κ → Stage κ → B κ
  target : OmegaOne → Stage κ → B κ
  grid : M.Grid b
  goals : M.Listed target
  palette : Palette p K (M.twice b)
  dense : ∀ j, ∀ d ≤ p.base, ∃ q : M.Star, q.base ≤ d ∧ q ≤ p ∧ cone q ≤ M.H (target j)

variable [M.Prepared] [M.Replacements] [M.Levels]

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

def Shielded (D : Set M.W) (W : G.Pre) :=
  ∀ t ∈ W.parts, Controls (M.joined t.1) D ∧ ∀ i ∈ t.2.1, i.val ∈ D

def Placed (D : Set M.W) (T : G.Post) :=
  ∀ t ∈ T.parts, Controls (M.joined t) D

def Supplies (D : Set M.W) (W : G.Pre) :=
  ∀ t ∈ W.parts, ∀ i a, Offers t.1 t.2 (M.H (G.pair i)) a →
    ∃ r : M.Star, r.base = a ∧ Family.Pure t.2 t.1 r ∧ cone r ≤ M.H (G.pair i) ∧
      Controls (M.joined r) D

theorem lots [HasHulls κ] [M.Basic] [M.Signals] [M.EdgeMap] [M.Logic] [M.Requests]
    [M.Arrays] [M.FiniteLists] [M.Codes] {J : Type} (size : #J < κ)
    (W : J → G.Pre) {D : Set M.W} (cover : Covered D) (zero : ⊥ ∈ D)
    (bound : ∀ j, G.Shielded D (W j)) (sub : ∀ j, ∀ t ∈ (W j).parts, t.1 ≤ G.p) :
    (∀ᶠ i in M.U, ∀ j, G.eligible (W j) i) ∧ ∃ E, Covered E ∧ ∀ j, G.Supplies E (W j) := by
  let I := Σ j, ↥(W j).parts
  let q := fun t : I => t.2.val.1
  let g := fun t : I => t.2.val.2
  have small : #I < κ := by
    rw [show #I = _ from mk_sigma (fun j => ↥(W j).parts)]
    exact sum_lt_of_isRegular M.regular size fun j => M.block_small (W j)
  have u := rows_of_coords (t := q) cover fun t => (bound t.1 _ t.2.property).1
  have w := guard_rows (g := g) cover zero fun t => (bound t.1 _ t.2.property).2
  have b : M.Grid G.pair := edges_grid G.p G.K G.grid
  obtain ⟨E,a,z⟩ := bounded_offers (q := q) (g := g) u w b.listed
  have y := (eligibility_tests (q := q) (g := g) G.p u w b).inter small fun t =>
    G.palette.add G.grid (sub t.1 _ t.2.property) (g t)
  exact ⟨y.mono fun _ e j t m => e ⟨j,t,m⟩,E,a,fun j t m => z ⟨j,t,m⟩⟩

theorem advance {j : OmegaOne} {H : Past η G.Post} {W : G.Pre}
    (h : Ready j H (G.starts j) W) {v : G.V} (a : G.attained η v)
    (e : ∀ x ∈ v.parts, G.eligible W x.2) {D : Set M.W} (solve : G.Supplies D W) :
    ∃ T : G.Post, G.Placed D T ∧ G.answersAll v T ∧
      ∀ r ∈ T.parts, G.starts j r ∧ StageOK j H r True := by
  let ok := fun t : M.Star => Controls (M.joined t) D ∧ G.holdsRow v t ∧ G.starts j t ∧ StageOK j H t True
  have dense : Block.DenseAt G.p.base (fun t : M.Star => t.base) ok := by
    intro b l
    obtain ⟨c,u,w,m,k⟩ := W.cover b l
    obtain ⟨d,f,x,hx,ds⟩ := v.cover c (u.trans l)
    have cert := (le_inf ((cone_mono ds).trans (a x hx).1) (cone_mono (f.trans k))).trans
      (e _ hx w m)
    obtain ⟨r,rd,t,rt,hit⟩ := certified_iff.mp cert d le_rfl
    obtain ⟨z,zr,sub,demand,c⟩ := solve w m x.2 _ (Offers.down rt hit)
    obtain ⟨s,old,shield⟩ := h _ m
    exact ⟨z,zr.le.trans (rd.trans (f.trans u)),c,⟨x,hx,zr.le.trans (rd.trans ds),demand⟩,
      G.starts_down _ _ _ sub.sub s,old.advance shield sub⟩
  obtain ⟨T,u⟩ := Block.build dense
  exact ⟨T,fun t m => (u t m).1,fun t m => (u t m).2.1,fun t m => (u t m).2.2⟩

end Game
end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
