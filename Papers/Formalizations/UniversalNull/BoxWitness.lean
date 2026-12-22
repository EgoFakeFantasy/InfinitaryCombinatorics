import Formalizations.UniversalNull.SelectBox
import Formalizations.UniversalNull.ResetPins
import Formalizations.UniversalNull.SameRow
import Formalizations.UniversalNull.CompatibleRead

/-! Extract a positive row of labels and test genuine refinements of
a tagged rectangle against it. The two sections may be unrelated names. -/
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
    (fam : Family_d pairs w P X F)
    (labels : Cond_order_d M K L K) (great : ∀ t, M.mem t K → ent t a L)
variable {τ : M.Domain}
    (fe : fin E) (index : TapeIndex_d M w E J)
    (single : UnaryBook_d pairs w P F π) (many : TensorBook_d pairs w P E J F π τ)
    (group : JointAction_d pairs w P X τ B R b A T C D V F G ψ)
    (hy : M.mem Y D) (inv : ∀ h, M.mem h G → ent Y Y h)
local_alias "lab" => Forest.Label_d M
variable {ξ : M.Domain} (ha : M.mem a K) (ck : Check_d M b w k)

include enum onto hw py ord top names step big reg fe index hy ck in
theoremₛ box_below (hx : M.mem x C) (xp : KPair_d M x p s)
    (yx : Below_d M C S C y x) (cl : Clopen_d M w P U)
    (rect : U = P ∨ ∃ u, Check_d M b U u ∧ Rect_d M B R A k u p s)
    (yes : M.mem w i → M.mem y Y) (no : ¬ M.mem w i → AvoidsEvent_d M S Y y) :
    ∃ I Q r, M.MemberSubset I U ∧ (∃ x, M.mem x I) ∧ CellRow_d pairs w P E Q ∧
      TrackBox_d M w P J Q I ∧ M.mem r B ∧ ent r p R ∧ ForceSide_d M B R b w Y I r i := by
  obtain_dep ⟨q,t₀,yq,hW,hq,_⟩ := (step.conditions y).mp yx.1
  have qp := ((two_step_le_l step yx.1 hx yq xp).mp yx.2.2).1
  obtain_dep ⟨Ω,g,gq⟩ := internal_generic_l ord enum onto hq.1 hq.2.1
  have gb := g.upward q b gq step.base hq.2.2
  obtain_dep ⟨e,check,all,inj⟩ := check_map_l ord zf g gb
  have ez := preserves_zfc_l ord Z g
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have ns : Name_d M B t₀ := ⟨W,hW,step.closed⟩
  obtain_dep ⟨s',vs⟩ := name_value_l (R := R) (z := B) (U := Ω) ns
  have cond := (two_step_fiber_l ord zf g step gb va s').mpr ⟨y,q,t₀,yx.1,gq,yq,vs⟩
  have inside : ∀ z, (extension_l M zf B R B Ω).mem z s' →
      InTree_d (extension_l M zf B R B Ω) (e w) (e U) z := by
    rcases rect with rfl|⟨u,cu,recU⟩
    · have rand := read_full_random Z ord g e hw py names inj all hq.1 gq va vt vp
      have dense := ((checked_law Z ez e inj all hw py).2 P' rand.2.1.1).1
      exact fun z hz => dense.2 z (((rand.1 s').mp cond).1.1 z hz)
    exact inside_below Z ord step ck g hx yq yx gq xp cu recU va vt
      (read_random Z ord names g hq.1 gq va vt vp) vs cond e check
  obtain_dep ⟨I,Q,r,sub,ne,row,box,hr,rq,side⟩ := box_from_section Z enum onto hw py ord top names
    step big reg g va vt vp gb hy e check inj all fe index yx.1 yq gq vs cl inside yes no
  exact ⟨I,Q,r,sub,ne,row,box,hr,
    ord.trans r q p hr hq.1 ((two_step_mem_l step xp).mp hx).2.1.1 rq qp.2.2,side⟩

include enum onto hw py sys ord top names pool step big reg fam labels great fe index single many group hy inv ha ck in
theoremₛ positive_box (nz : Y ≠ z) :
    ∃ I Q p ξ, CellRow_d pairs w P E Q ∧ TrackBox_d M w P J Q I ∧
      M.mem p B ∧ fn ξ E K ∧ ColorRow pairs w P Q p ξ ∧ ForceSide_d M B R b w Y I p P := by
  obtain_dep ⟨x,hx⟩ := nonempty_open Z reg nz
  have xc := (((reg.1 Y).mp hy).1 x hx).1
  obtain_dep ⟨q,s,xq,_⟩ := (step.conditions x).mp xc
  have yes : M.mem w P := (py w).mpr (fun _ h => h)
  obtain_dep ⟨I,Q,r,_,_,row,box,hr,_,side⟩ := box_below Z enum onto hw py ord top names step big reg
    fe index hy ck xc xq ⟨xc,Insertion.proper Z xc,big.refl x xc⟩ (CantorMass.full hw P) (.inl rfl)
    (fun _ => hx) (fun bad => (bad yes).elim)
  obtain_dep ⟨b',hb',above,flat⟩ := Forest.constant_top Z sys hw ha great
  have pins : Pins_d pairs w P K Q E b' :=
    fun _ _ _ _ => ⟨a,ha,fun _ _ k hk x hx _ => flat k hk x hx⟩
  obtain_dep ⟨p,hp,_,pin,dec⟩ := reset_pins Z enum onto hw py sys ord top names pool step big reg fam labels great fe index single many group hy inv row box
    (box_clopen Z hw py fe index row box) P b' hb' pins r hr (above r hr) side
  obtain_dep ⟨ξ,fi,cols⟩ := color_row Z hw py sys hp row pin
  exact ⟨I,Q,p,ξ,row,box,hp,fi,cols,dec⟩

include enum onto hw py sys ord top names step big reg labels fe index hy ck in
theoremₛ negative_box (fi : fn ξ E K) (hx : M.mem x C)
    (rect : TupleRect_d pairs w P E J L B R b A k ξ x)
    (yx : Below_d M C S C y x) (no : AvoidsEvent_d M S Y y) :
    ∃ U Q q, CellRow_d pairs w P E Q ∧ TrackBox_d M w P J Q U ∧
      M.mem q B ∧ TaggedRow pairs w P Q L q ξ ∧ ForceSide_d M B R b w Y U q w := by
  obtain_dep ⟨p,s,U,u,xp,cl,cu,rc,tags⟩ := rect
  obtain_dep ⟨I,Q,q,sub,⟨x',hx'⟩,row,box,hq,qp,side⟩ :=
    box_below Z enum onto hw py ord top names step big reg fe index hy ck hx xp yx cl
      (.inr ⟨u,cu,rc⟩) (fun h => (KP.mem_irrefl_d kp w h).elim) (fun _ => no)
  have tags' := tagged_row Z hw py index row box hx' sub tags
  exact ⟨I,Q,q,row,box,hq,fun c A t ca ct => tagged_refine Z sys (fi.output_mem_of_pairMember ct)
    qp (tags' c A t ca ct) labels,side⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
