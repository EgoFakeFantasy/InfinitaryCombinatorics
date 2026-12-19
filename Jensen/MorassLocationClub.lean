import MorassReflectingClub
import CondenseLevels

/-! # A closed club of canonical projections

At a first location generated from κ choose the least finite
generator. The reflecting heights form a club. Every such height
recovers the first location of the projected ordinal and its own
least generator. No assumption on the cofinality of β is needed.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ location_bounds (arc : Archive Z ω T A)
    (lim : M.IsLimitOrdinal β) (wb : M.mem ω β)
    (loc : Location_d (pairs Z) ω A β U L B W E s) :
    ReflectedBounds_d (pairs Z) ω B W s β U := by
  have ne : ∃ e, M.mem e s := Classical.byContradiction fun no =>
    arc.bottom_above_omega loc.1 lim wb loc.2.1 loc.2.2.1
      (fun e es => no ⟨e,es⟩) loc.2.2.2.2.1
  exact ReflectedBounds_d.full Z ((arc.good loc.1).ord.sub loc.2.2.2.1.1) lim
    loc.2.1 ne loc.2.2.2.2.2

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate CanonicalProjection_d / canonicalProjection_m (ω A U L B W s κ β p i) in M using I :=
  ⟪∃ X V N D R F t m j δ, ReflectingHull_d(ω,U,B,W,s,κ,β,p,i,X) ∧
    Transitions.iso_sat(X,V,j) ∧ Respects_d(j,L,N) ∧ FixedBy_d(j,i) ∧
    rd_entry0_sat_l(κ,i,j) ∧ Copies_d(j,p,m) ∧ OrdinalTrace_d(j,V,β,δ) ∧
    Formula.satisfies_isOrdinal_iff(δ) ∧ i ∈ δ ∧
    Location_d(ω,A,δ,V,N,D,R,F,t) ∧ Standard_d(ω,V,N,D,t,i,m)⟫

set_predicate LocationClub_d / locationClub_m () in M using I :=
  ⟪∀ ω κ β T A U L B W E s, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → κ ∈ β → Formula.satisfies_isLimitOrdinal_iff(β) →
    Formula.satisfies_isTransitive_iff(T) →
    (∀ V N D R F, Level_d(A,V,N,D,R,F) ↔ Fine.Node_d(ω,T,V,N,D,R,F)) →
    Location_d(ω,A,β,U,L,B,W,E,s) → (∃ q, Generates_d(ω,U,B,s,κ,q)) →
    ∃ p C, Standard_d(ω,U,L,B,s,κ,p) ∧ Oc_club_d(κ,C) ∧
      (∀ i, i ∈ C ↔ i ∈ κ ∧ Formula.satisfies_isLimitOrdinal_iff(i) ∧
        ReflectingHeight_d(ω,U,B,W,s,κ,β,p,i)) ∧
      (∀ i ∈ C, CanonicalProjection_d(ω,A,U,L,B,W,s,κ,β,p,i)) ∧
      ∀ b ∈ κ, ∀ i ∈ C, (Same_d(i,b) ∨ i ∈ b) →
        ∃ d ∈ C, (Same_d(d,b) ∨ d ∈ b) ∧
          ∀ l ∈ C, (Same_d(l,b) ∨ l ∈ b) → Same_d(l,d) ∨ l ∈ d⟫

end

def locationClub : Sentence := ⟨locationClub_m,locationClub_m_freeClosed⟩

theoremₛ locationClub_models (H : M.Models ZFC) : M.SatisfiesSentence locationClub := by
  let Z := ZFC.models_zf_l H
  let I := pairs Z
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (locationClub_sat_l I Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  rintro ω κ β T A U L B W E s hw wk reg kb lim tr arr loc ⟨q,q₀⟩
  have base : Base Z ω κ := ⟨H,hw,wk,reg⟩
  have arc : Archive Z ω T A := ⟨hw,tr,fun {_ _ _ _ _} => arr _ _ _ _ _⟩
  have g := arc.good loc.1
  obtain ⟨p,std⟩ := standard_ex Z hw g.well q₀
  have data : SparseBasis Z ω U B W s :=
    ⟨g.toBasis.cut loc.2.2.2.1.1,g.sparseBase,g.sparseTop.sub Z loc.2.2.2.1.1⟩
  have ctx : BoundStages Z ω κ U B W s β p :=
    ⟨base,data,std.1,location_bounds arc lim (lim.1.transitive _ kb _ wk) loc⟩
  obtain ⟨J,club,below⟩ := ctx.club (loc.2.1 _ kb)
  obtainₛ C, read := ⟪i ∈ κ | Formula.satisfies_isLimitOrdinal_iff(i) ∧
    ReflectingHeight_d(ω,U,B,W,s,κ,β,p,i)⟫ using I
  refine ⟨p,C,std,?_,read,?_,?_⟩
  · apply Square.club_iff.mp
    refine ⟨fun i m => ((read i).mp m).1,?_,?_⟩
    · intro b bk
      obtain ⟨i,ik,m,l⟩ := (Square.club_iff.mpr club).2.1 b bk
      exact ⟨i,ik,(read _).mpr (below _ m),l⟩
    intro d dk ne co
    have dl : M.IsLimitOrdinal d := ⟨base.ord.mem dk,ne,fun x m =>
      (co x m).imp fun _ v => ⟨v.1,v.2.2⟩⟩
    refine (read _).mpr ⟨dk,dl,reflecting_limit data.toBasis dl ?_⟩
    intro l ld
    obtain ⟨i,id',m,li⟩ := co _ ld
    exact ⟨i,id',li,((read _).mp m).2.2⟩
  · intro i m
    obtain ⟨ik,il,X,h⟩ := (read _).mp m
    obtain ⟨V,N,D,R,F,t,u,j,δ,l,a,image,lt,o,cc,r⟩ :=
      h.condense arc.hierarchy loc.1 loc.2.2.2.1 lim.1 kb ik il std
    exact ⟨X,V,N,D,R,F,t,u,j,δ,h,r.sy.iso,r.order,cc.id,cc.mark h.2.1,cc.par,image,o,lt,l,a⟩
  intro b bk i m le
  obtain ⟨ik,il,h⟩ := (read _).mp m
  obtain ⟨d,dk,db,dl,k,last⟩ := greatest_reflecting_height data.toBasis base.ord bk ik le il h
  refine ⟨d,(read _).mpr ⟨dk,dl,k⟩,db,?_⟩
  intro l lm lb
  obtain ⟨lk,ll,u⟩ := (read _).mp lm
  exact last l lk lb ll u

theoremₛ locationClub_derives : Derives ZFC locationClub :=
  of_models (.zf .extensionality) fun _ => locationClub_models

theoremₛ locationClub_in_L_derives : Derives ZF (inL locationClub) :=
  in_L _ fun _ h => locationClub_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.Morass
