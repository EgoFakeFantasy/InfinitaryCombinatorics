import Formalizations.UniversalNull.CopyCounts

/-! The filter on matched trials preserves exact limits, even for
a real having two possible closed-grid descriptions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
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
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Disintegration
open Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

variable (hw : M.IsOmega w) (tr : Trials_d pairs w J I H)
    (tr' : Trials_d pairs w K N O)
    (cut : ∀ Y, M.mem Y O ↔ M.MemberSubset Y N ∧ JointTail_d pairs w H N f F P Y)

include hw in
theoremₛ one_test (x : M.Domain) : ∃ E, fin E ∧ M.mem x E := by
  obtainₛ E,one := ⟪{x}⟫
  obtain ⟨e,empty,_⟩ := hw.1.1
  exact ⟨E,ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty) (a := x)
    (fun y => (one y).trans ⟨Or.inr,fun h => h.elim (fun v => (empty y v).elim) id⟩),
    (one x).mpr rfl⟩

include hw tr tr' cut in
theoremₛ carry_rate (xx : ent x X f) (hn : M.mem n w) (good : Frequent_d pairs H F n x) :
    Frequent_d pairs O P n X := by
  obtain ⟨E,fe,xe⟩ := one_test Z hw x
  obtain ⟨W,wh,ok⟩ := good
  obtainₛ V,rule := ⟪T ∈ N | enough_sat_l(P,n,X,T)⟫ using pairs
  refine ⟨V,(cut V).mpr ⟨fun _ h => ((rule _).mp h).1,E,fe,W,wh,?_⟩,
    fun _ h => ((rule _).mp h).2⟩
  intro D dw T tn c
  exact (rule T).mpr ⟨tn,copy_rate Z hw (tr.1 _ (tr.2.1.1 _ wh _ dw)).2.1
    (tr'.1 _ tn).2.1 c xe xx hn (ok _ dw)⟩

include hw tr tr' cut in
theoremₛ carry_limit {H₁ : M.Domain} (sub : M.MemberSubset O H₁) (xx : ent x X f)
    (lim : Limit_d pairs w H F x r) : Limit_d pairs w H₁ P X r := by
  obtain ⟨E,fe,xe⟩ := one_test Z hw x
  refine ⟨lim.1,?_⟩
  intro n k nk
  obtain ⟨W,wh,ok⟩ := lim.2 n k nk
  obtainₛ V,rule := ⟪T ∈ N | countCell_sat_l(P,X,n,k,T)⟫ using pairs
  refine ⟨V,sub V ((cut V).mpr ⟨fun _ h => ((rule _).mp h).1,E,fe,W,wh,?_⟩),
    fun _ h => ((rule _).mp h).2⟩
  intro D dw T tn c
  exact (rule T).mpr ⟨tn,copy_cell Z hw (tr.1 _ (tr.2.1.1 _ wh _ dw)).2.1 (tr'.1 _ tn).2.1
    c xe xx (lim.1.input_mem_of_pairMember nk) (ok _ dw)⟩

theoremₛ class_below (locus : Locus_d pairs A R o U Q)
    (res : Restricted_d M Q R V) (reg : Regular_d M Q V C S z)
    (xc : M.mem X C) (cl : Class_d M U Q x X) (yc : M.mem Y C) (xy : M.mem x Y) :
    ent X Y S := by
  have op := (reg.1 _).mp yc
  refine (reg.2.2 _ _).mpr ⟨xc,yc,?_⟩
  intro p px
  have hp := ((cl p).mp px).1
  apply op.2.2 _ hp (Insertion.proper Z hp)
  intro q qp
  have qx := ((reg.1 _).mp xc).2.1 p q hp qp px
  obtain ⟨W,wu,qw⟩ := (locus.2 _).mp qp.1
  obtain ⟨d,dw,dq,dx⟩ := (locus.1 W wu).1.2.2.2 _ qw _ (((cl q).mp qx).2 W wu qw)
  have hd := (locus.2 d).mpr ⟨W,wu,dw⟩
  exact ⟨d,⟨hd,Insertion.proper Z hd,(res _ _).mpr ⟨hd,qp.1,dq⟩⟩,
    op.2.1 x d (op.1 x xy).1 ⟨hd,Insertion.proper Z hd,
      (res _ _).mpr ⟨hd,(op.1 x xy).1,dx⟩⟩ xy⟩

include hw tr tr' cut in
theoremₛ carry_positive (locus : Locus_d pairs A R o U Q)
    (res : Restricted_d M Q R V) (reg : Regular_d M Q V C S z)
    (ff : fn f A C) (graph : ∀ x X, ent x X f ↔ M.mem x A ∧ Class_d M U Q x X)
    (pan : Panel_d pairs C S z K P)
    (freq : ∀ x, M.mem x Q → ∃ n, M.mem n w ∧ Frequent_d pairs H F n x) :
    Samples.Positive_d pairs w C z O P := by
  obtain ⟨_,_,_,states⟩ := pan
  intro Y yc nz
  obtain ⟨x,xy⟩ := Insertion.nonempty_open Z reg nz
  have xq := (((reg.1 _).mp yc).1 x xy).1
  obtain ⟨n,hn,h⟩ := freq x xq
  obtain ⟨W,wu,xw⟩ := (locus.2 _).mp xq
  obtain ⟨X,xc,xx⟩ := ff.2.2 x ((locus.1 _ wu).1.1 _ xw)
  have le := class_below Z locus res reg xc ((graph _ _).mp xx).2 yc xy
  refine ⟨n,hn,frequency_mono Z tr' ?_ (carry_rate Z hw tr tr' cut xx hn h)⟩
  rintro j _ ⟨T,jt,xt⟩
  exact ⟨T,jt,(states j T jt).2.1 _ xt _ yc le⟩

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
