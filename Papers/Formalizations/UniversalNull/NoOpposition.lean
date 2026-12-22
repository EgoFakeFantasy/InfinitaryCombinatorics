import Formalizations.UniversalNull.OpposeAll
import Formalizations.UniversalNull.MassDecision

/-! If every terminal had an opposing rectangle, the common forest
condition would force the positive key to be covered at forbidden cost. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (fixed : ∀ f g, Reorders_d M w P B R f g → ent b b g)
    (fam : Family_d pairs w P X F) (book : SpatialBook_d pairs w P F π)
    (labels : Cond_order_d M K L K) (great : ∀ p, M.mem p K → ent p a L)
    (tapes : UnaryBook_d pairs w P F π)
    (group : JointAction_d pairs w P X π B R b A T C D V F G ψ)
    (inv : ∀ h, M.mem h G → ent Y Y h)
local_alias "Ext" => extension_l M zf B R B

include Z enum onto hw py ord names step big in
theoremₛ no_paid (op : Ropen_d C S C Y) (xy : M.mem x Y) (xp : KPair_d M x p s)
    (hd : M.mem d B) (hk : M.mem k w) (hh : M.mem h w)
    (mass : MassAt_d M B R b w k h d s) (hn : M.mem n w) (power : pow I n)
    (idx : M.IsSetInjectionFromTo pairs J I w) (late : ∀ i j, ent i j J → ¬ M.mem j h)
    (hq : M.mem q B) (qp : ent q p R) (qd : ent q d R)
    (allPaid : ∀ i, M.mem i I → Paid_d M B R b C S Y w k n i J q) : False := by
  have hx := (op.1 x xy).1
  obtain ⟨hs,hp,_⟩ := (two_step_mem_l step xp).mp hx
  obtain_dep ⟨Ω,g,gq⟩ := internal_generic_l ord enum onto hq (proper Z hq)
  have gp := g.upward q p gq hp.1 qp
  have gb := g.upward p b gp step.base hp.2.2
  obtain_dep ⟨e,check,all,inj⟩ := check_map_l ord zf g gb
  have ez := preserves_zfc_l ord Z g
  have nat := (checked_law Z ez e inj all hw py).1
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have ns : Name_d M B s := ⟨W,hs,step.closed⟩
  obtain_dep ⟨s',vs⟩ := name_value_l (R := R) (z := B) (U := Ω) ns
  have rand := read_full_random Z ord g e hw py names inj all hp.1 gp va vt vp
  have hs' := (two_step_fiber_l ord zf g step gb va s').mpr ⟨x,p,s,hx,gp,xp,vs⟩
  have mass' := (mass_truth Z ord step.base g e check vs).mp ⟨d,g.upward q d gq hd qd,mass⟩
  have powers := RandomCode.finite_power Z ez e inj all hw nat ⟨n,hn,CantorMass.refl Z n⟩ power
  refine key_series ez nat rand.2.1.1 ((image_member_l e inj all).mpr hh) mass' powers
    (J := e J) ?_ ?_ ?_
  · intro i i' j ij ij'
    obtain_dep ⟨u,v,uv,rfl,rfl⟩ := image_entry_pull_l kp ez.1 e inj all ij
    obtain_dep ⟨a,b,ab,rfl,eq⟩ := image_entry_pull_l kp ez.1 e inj all ij'
    have eq' := inj eq
    subst b
    exact congrArg e (idx.2 _ _ _ uv ab)
  · intro i j ij
    obtain_dep ⟨u,v,uv,rfl,rfl⟩ := image_entry_pull_l kp ez.1 e inj all ij
    exact fun vh => late u v uv ((image_member_l e inj all).mp vh)
  intro i' hi'
  obtain_dep ⟨i,hi,rfl⟩ := (all I i').mp hi'
  obtain_dep ⟨j,hj,l,_,r,hr,ij,sl,sr,y,hy,v,u,yv,qv,avoid,fill⟩ := allPaid i hi
  obtain ⟨hu,hv,_⟩ := (two_step_mem_l step yv).mp hy
  have gv := g.upward q v gq hv.1 qv
  have nu : Name_d M B u := ⟨W,hu,step.closed⟩
  obtain_dep ⟨u',vu⟩ := name_value_l (R := R) (z := B) (U := Ω) nu
  have hu' := (two_step_fiber_l ord zf g step gb va u').mpr ⟨y,v,u,hy,gv,yv,vu⟩
  have apart : ¬ Cmp_d (Ext Ω) A' T' A' s' u' := by
    rintro ⟨a,as',au'⟩
    obtain_dep ⟨c,_,_,_,_,_,cx,cy⟩ := two_step_common_l ord zf g step big va vt
      hx hy xp yv gp gv vs vu as'.1 as'.2.2 au'
    exact avoid c (op.2.1 x c hx cx xy) cy.2.2
  have fill' := (fill_truth Z ord step.base g e check vu).mp ⟨v,gv,fill⟩
  obtain_dep ⟨U,err,cov⟩ := small_piece ez nat rand ((image_member_l e inj all).mpr hk)
    ((image_member_l e inj all).mpr hn) ((image_member_l e inj all).mpr hr)
    ((image_member_l e inj all).mpr sr.predecessor_mem) hs' hu' apart fill'
  exact ⟨e j,e l,U,(image_member_l e inj all).mpr hj,
    (image_entry_iff_l e inj all (KP.exists_pair kp) ez.1 _ _ _).mp ij,
    (image_successor_iff_l kp ez.1 e inj all).mp sl,err,cov⟩

include Z enum onto hw py sys ord top names pool step big reg fam labels great tapes group inv in
theoremₛ no_opposition (hy : M.mem Y D) (xy : M.mem x Y) :
    ¬ Opponents_d M w P K L B R b C S Y := by
  intro many
  have op := (reg.1 Y).mp hy
  have hx := (op.1 x xy).1
  obtain_dep ⟨p,s,xp,_,hp,_⟩ := (step.conditions x).mp hx
  obtain_dep ⟨q,d,k,h,hq,hd,hk,hh,qp,qd,mass⟩ := decide_mass Z enum onto ord hw py names step hx xp
  obtain_dep ⟨_,n,hn,level⟩ := (sys.2.1 q).mp hq
  obtainₛ I,power := ⟪𝒫(n)⟫
  obtain_dep ⟨J,idx,late⟩ := tail_index Z hw hh (ZF.finite_countable_l pairs zf hw
    (small_words Z hw hn power))
  obtain_dep ⟨v,hv,vq,paid⟩ := oppose_all Z enum onto hw py sys ord top names pool step reg fam
    labels great tapes group inv hy many hk hn hq level power idx
  exact no_paid Z enum onto hw py ord names step big op xy xp hd hk hh mass hn power idx late hv
    (ord.trans v q p hv hq hp.1 vq qp) (ord.trans v q d hv hq hd vq qd) paid

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
