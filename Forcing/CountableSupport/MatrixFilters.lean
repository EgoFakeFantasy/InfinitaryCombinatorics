import MatrixSuborder

/-! Generic filters, reductions and predensity relative to a smaller intermediate model. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}

include Z in
/-- Test a complete inclusion by pulling back actual generics. A
failure of reduction gives one definable dense set of conditions
incompatible with x. Here countability is used only to produce a
generic through that particular condition. -/
theoremₛ of_filters (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (L : order D V D) (sub : M.MemberSubset B D)
    (le : ∀ p, M.mem p B → ∀ q, M.mem q B → (ent p q V ↔ ent p q R))
    (cut : ∀ G, Generic_d M D V D G → Generic_d M B R B (fun p => M.mem p B ∧ G p)) :
    Complete_d M B R D V := by
  refine ⟨sub,le,?_,?_⟩
  · intro p hp q hq
    constructor
    · rintro ⟨x,xp,xq⟩
      obtain_dep ⟨G,g,gx⟩ := internal_generic_l L enum onto xp.1 xp.2.1
      obtain_dep ⟨r,gr,rp,rq⟩ := (cut G g).directed p q
        ⟨hp,g.upward x p gx (sub p hp) xp.2.2⟩ ⟨hq,g.upward x q gx (sub q hq) xq⟩
      exact ⟨r,⟨gr.1,nz Z gr.1,rp⟩,rq⟩
    rintro ⟨x,xp,xq⟩
    exact ⟨x,⟨sub x xp.1,nz Z (sub x xp.1),(le x xp.1 p hp).mpr xp.2.2⟩,(le x xp.1 q hq).mpr xq⟩
  intro x hx
  obtain_dep ⟨G,g,gx⟩ := internal_generic_l L enum onto hx (nz Z hx)
  obtainₛ A,law := ⟪q ∈ B | ¬ cmp_sat_l(D,V,D,x,q)⟫
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨p,gp⟩ := (cut G g).inhabited
  obtain_dep ⟨q,gq,qa⟩ := (cut G g).meets p gp A (by
    intro r rp
    apply Classical.byContradiction
    intro bad
    exact no ⟨r,rp.1,fun q hq qr => Classical.byContradiction fun nc =>
      bad ⟨q,⟨hq,nz Z hq,qr⟩,(law q).mpr ⟨hq,nc⟩⟩⟩)
  obtain_dep ⟨s,gs,sx,sq⟩ := g.directed x q gx gq.2
  exact ((law q).mp qa).2 ⟨s,⟨(g.proper s gs).1,(g.proper s gs).2,sx⟩,sq⟩

/- The image of the dense set need only be predense. It may miss
many conditions, even whole cones, as a subset of the larger order. -/
variable (M : Structure.{u}) in
set_predicate Predense_d / predense_m (D V X) in M :=
  ⟪∀ x ∈ D, ∃ y ∈ X, y ∈ D ∧ cmp_sat_l(D,V,D,x,y)⟫

include Z in
theoremₛ meets_predense (g : Generic_d M D V D Ω) (pred : Predense_d M D V X) :
    ∃ p, M.mem p X ∧ Ω p := by
  obtainₛ Y,law := ⟪r ∈ D | ∃ y ∈ X, y ∈ D ∧ entry_sat_l(r,y,V)⟫
  obtain_dep ⟨p,gp⟩ := g.inhabited
  obtain_dep ⟨r,gr,ry⟩ := g.meets p gp Y (by
    intro x xp
    obtain_dep ⟨y,hx,hy,r,rx,ry⟩ := pred x xp.1
    exact ⟨r,rx,(law r).mpr ⟨rx.1,y,hx,hy,ry⟩⟩)
  obtain_dep ⟨_,y,hx,hy,ry⟩ := (law r).mp ry
  exact ⟨y,hx,g.upward r y gr hy ry⟩

/-- Relative completeness tests only the dense sets in the smaller
prefix extension. This distinction matters for Suslin iterands. -/
structure Relative {L : Structure.{u}} (ι : M.Domain → L.Domain)
    (B R : M.Domain) (D V : L.Domain) : Prop where
  mem : ∀ p, M.mem p B → L.mem (ι p) D
  mono : ∀ p, M.mem p B → ∀ q, M.mem q B → ent p q R → Entry_d L (ι p) (ι q) V
  reflect : ∀ p, M.mem p B → ∀ q, M.mem q B → Cmp_d L D V D (ι p) (ι q) → cmp B R B p q
  dense : ∀ X, Dense_set_d M B R B X → Predense_d L D V (ι X)

end Matrix
end InfinitaryCombinatorics.CountableSupport
