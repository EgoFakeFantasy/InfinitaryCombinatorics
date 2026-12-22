import Formalizations.UniversalNull.PreparationAntichain

/-! Capture in a single poset of pointed diagrams. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)

variable (M : Structure.{u}) in
set_predicate Capture_d / capture_m (B R z I U e) in M :=
  ⟪∀ x ∈ I, ∀ p ∈ e, ∀ q, below_sat_l(B,R,z,q,p) → entry_sat_l(x,q,U) →
    ∃ r ∈ e, entry_sat_l(r,p,R) ∧ ∃ y ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(y,z) ∧ entry_sat_l(x,y,U) ∧ entry_sat_l(r,y,R)⟫

/-- Simultaneous reading in the combined forcing. Each row of U is
arbitrary. If it has an extension below p then its downward closure
already meets the final fibre below p. -/
theoremₛ capture (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w a)
    (unc : ¬ card a w) (sys : Fibres M B R z D S)
    (ccc : ∀ e, M.mem e D → Ccc_d M pairs w e R z)
    (strat : Strategy_d pairs D S d a H) (small : card I a) (U : M.Domain) :
    ∃ e, M.mem e D ∧ ent e d S ∧ Capture_d M B R z I U e := by
  obtainₛ X,px := ⟪a × I⟫ using pairs
  obtain_dep ⟨J,hj⟩ := ZF.infinite_product_l pairs zf hw inf (CantorMass.inc Z fun _ h => h) small px
  have oa := inf.1.1
  obtain_dep ⟨s,hist,play⟩ := play_sequence Z hw oa strat hj I U B R z
  obtain_dep ⟨e,he,ed,_,past⟩ := strat a s (.inr (fun _ => Iff.rfl)) hist
  have loc i t q (hi : M.mem i a) (it : ent i t s) (tq : Point_d M t q) :
      ∃ g, M.mem g D ∧ ent e g S ∧ M.mem q g := by
    obtain_dep ⟨g,hg,eg,p,hp,tp⟩ := (past i hi t it).1
    exact ⟨g,hg,eg,point_unique tp tq ▸ hp⟩
  have inside p (hp : M.mem p e) := sys.inside e he p hp
  refine ⟨e,he,ed,?_⟩
  intro x hx p hp q hq xq
  apply Classical.byContradiction
  intro miss
  obtain_dep ⟨f,hf,qf⟩ := sys.located q hq.1 hq.2.1
  have fe := sys.drop f e hf he q p qf hp hq.2.2
  have avoid i t y (hi : M.mem i a) (it : ent i t s) (ty : Point_d M t y) (xy : ent x y U) :
      ¬ Cmp_d M B R z q y := by
    intro h
    obtain_dep ⟨g,hg,eg,yg⟩ := loc i t y hi it ty
    obtain_dep ⟨r,hr,ry⟩ := h
    have rp := sys.order.trans r q p hr.1 hq.1 (inside p hp).1 hr.2.2 hq.2.2
    obtain_dep ⟨u,hu,up,uy⟩ := sys.reflect e g he hg eg p y hp yg
      ⟨r,⟨hr.1,hr.2.1,rp⟩,ry⟩
    have hy := sys.inside g hg y yg
    exact miss ⟨u,hu,up,y,hy.1,hy.2,xy,uy⟩
  obtainₛ K,turn := ⟪i ∈ a | turn_sat_l(a,I,J,i,x)⟫
  have fresh i t (hi : M.mem i K) (it : ent i t s) :
      ∃ y, Point_d M t y ∧ ent x y U ∧ ∀ j, M.mem j i → ∀ l u, ent j l s →
        Point_d M l u → ent x u U → ¬ Cmp_d M B R z y u := by
    obtain ⟨ia,ix⟩ := (turn i).mp hi
    obtain_dep ⟨v,cut,go⟩ := play i ia t it
    obtain_dep ⟨r,vr,rq⟩ := (past i ia t it).2 v cut f hf fe q qf
    have trial : Fresh_d M B R z H U v i x r := by
      refine ⟨vr,q,hq.1,rq,xq,?_⟩
      intro j ji l u jl
      exact avoid j l u (oa.transitive i ia j ji) ((cut.2 j l).mp jl).2
    obtain_dep ⟨_,y,_,ty,xy,prev⟩ := go x ix ⟨r,trial⟩
    exact ⟨y,ty,xy,fun j ji l u jl => prev j ji l u ((cut.2 j l).mpr ⟨ji,jl⟩)⟩
  have old i j r u (hi : M.mem i K) (hj : M.mem j K) (ji : M.mem j i)
      (hr : M.mem r e) (hu : M.mem u e) (ri : Refinement_d M r i s R)
      (uj : Refinement_d M u j s R) : ¬ Cmp_d M e R z r u := by
    rintro ⟨v,hv,vu⟩
    obtain_dep ⟨t,b,it,tb,rb⟩ := ri
    obtain_dep ⟨l,c,jl,lc,uc⟩ := uj
    obtain_dep ⟨b',tb',xb,prev⟩ := fresh i t hi it
    obtain_dep ⟨c',lc',xc,_⟩ := fresh j l hj jl
    obtain_dep ⟨g,hg,_,bg⟩ := loc i t b ((turn i).mp hi).1 it tb
    obtain_dep ⟨k,hk,_,ck⟩ := loc j l c ((turn j).mp hj).1 jl lc
    have bv := sys.order.trans v r b (inside v hv.1).1 (inside r hr).1
      (sys.inside g hg b bg).1 hv.2.2 rb
    have cv := sys.order.trans v u c (inside v hv.1).1 (inside u hu).1
      (sys.inside k hk c ck).1 vu uc
    exact prev j ji l c jl lc (point_unique lc' lc ▸ xc)
      ⟨v,⟨(inside v hv.1).1,hv.2.1,point_unique tb tb' ▸ bv⟩,cv⟩
  apply unc
  refine CantorMass.trans Z (many_turns Z px hj hx turn)
    (count_refinements Z (sys.localOrder he) (fun q h => (inside q h).2)
      (ccc e he) (s := s) ?_ ?_)
  · intro i hi
    obtain_dep ⟨t,it⟩ := (hist.1.2.2 i).mp ((turn i).mp hi).1
    obtain_dep ⟨g,hg,eg,y,yg,ty⟩ := (past i ((turn i).mp hi).1 t it).1
    obtain_dep ⟨r,hr,ry⟩ := sys.lift e g he hg eg y yg
    exact ⟨r,hr,t,y,it,ty,ry⟩
  intro i j r u hi hj hr hu ri uj cmp
  rcases oa.compare_eq_l Z.1 ((turn i).mp hi).1 ((turn j).mp hj).1 with eq | ij | ji
  · exact eq
  · obtain_dep ⟨v,hv,vu⟩ := cmp
    exact (old j i u r hj hi ij hu hr uj ri ⟨v,⟨hv.1,hv.2.1,vu⟩,hv.2.2⟩).elim
  exact (old i j r u hi hj ji hr hu ri uj cmp).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
