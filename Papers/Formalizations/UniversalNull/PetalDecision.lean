import Formalizations.UniversalNull.MatrixSeparation
import Formalizations.UniversalNull.FibreTest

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
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen

include Z in
theoremₛ choose_restriction (d R : M.Domain) :
    ∃ V, ∀ x y, ent x y V ↔ M.mem x d ∧ M.mem y d ∧ ent x y R := by
  obtainₛ V,_gr,rel := ⟪x,y ∈ d | entry_sat_l(x,y,R)⟫ using pairs
  exact ⟨V,rel⟩

include prep gen in
theoremₛ petal_decision (hs : M.mem s D) (hit : ∃ p, M.mem p s ∧ Ω p)
    (read : ReadsIndex_d M w B R H s i) (hn : M.mem n w)
    (low : Lower_d M B R B (fun p => RowBit_d M H i n p)) :
    ∃ q, M.mem q s ∧ Ω q ∧ ∀ r, M.mem r s → ent r q R →
      (RowBit_d M H i n r ↔ ∃ v, Ω v ∧ RowBit_d M H i n v) := by
  obtain_dep ⟨J,rel⟩ := choose_restriction Z s R
  have g := prep.sys.isolate Z hs rel (prep.sys.local_generic Z hs gen hit)
  have down : Lower_d M s J s (fun q => RowBit_d M H i n q) := by
    intro p q hp qp
    have hq := prep.sys.inside _ hs _ qp.1
    exact low p q (prep.sys.inside _ hs _ hp).1 ⟨hq.1,hq.2,((rel q p).mp qp.2.2).2.2⟩
  obtain_dep ⟨p,gp⟩ := g.inhabited
  obtain_dep ⟨q,gq,_,vote⟩ := settle_bit Z (prep.sys.restricted_order Z hs rel) g gp down
  refine ⟨q,gq.1,gq.2,?_⟩
  intro r hr rq
  exact (vote r hr ((rel _ _).mpr ⟨hr,gq.1,rq⟩)).trans (index_read Z prep gen hs hit read hn low).symm

include prep gen in
theoremₛ common_three (hu : M.mem u D) (hit : ∃ x, M.mem x u ∧ Ω x)
    (he : M.mem e D) (ue : ent u e S) (hs : M.mem s D) (us : ent u s S)
    (hp : M.mem p e) (gp : Ω p) (hq : M.mem q s) (gq : Ω q) (hy : M.mem y u) (gy : Ω y) :
    ∃ z, M.mem z u ∧ ent z p R ∧ ent z q R ∧ ent z y R := by
  have g := prep.sys.local_generic Z hu gen hit
  obtain_dep ⟨v,gv,vp⟩ := prep.sys.refine_hit Z gen hu hit he ue hp gp
  obtain_dep ⟨w',gw,wq⟩ := prep.sys.refine_hit Z gen hu hit hs us hq gq
  obtain_dep ⟨r,gr,rv,rw'⟩ := g.directed v w' gv gw
  obtain_dep ⟨z,gz,zr,zy⟩ := g.directed r y gr ⟨hy,gy⟩
  have le {a b c} (ga : Ω a) (gb : Ω b) (gc : Ω c) :=
    prep.sys.order.trans a b c (gen.proper _ ga).1 (gen.proper _ gb).1 (gen.proper _ gc).1
  exact ⟨z,gz.1,le gz.2 gv.2 gp (le gz.2 gr.2 gv.2 zr rv) vp,
    le gz.2 gw.2 gq (le gz.2 gr.2 gw.2 zr rw') wq,zy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
