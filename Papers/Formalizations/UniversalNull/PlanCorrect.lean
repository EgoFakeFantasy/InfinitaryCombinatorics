import Formalizations.UniversalNull.PlanColumn
import Formalizations.UniversalNull.ImageTests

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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
variable (ou : Cond_order_d M U T U) (pg : Projection_d pairs U T D V g)
    (nt : Name_d M D t) (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "liveC" => Accepted M f
local_alias "liveU" => Accepted M g
variable (sec : Section_d pairs U T D V g l) (hd : M.mem d U) (high : ∀ u, M.mem u U → ent u d T)
    (ox : Cond_order_d M X B X) (hc : M.mem c X) (roof : ∀ i, M.mem i X → ent i c B)
    (km : PointMap_d pairs U T X B c k) (comp : Composite_d M l k L)

variable (pq : Projection_d pairs P O D V q)
    (view : PlanView Z od w b U T g C S f P O q J t)
    (desc : RowDescent_d M D V b t U C f H)
    (oa : Cond_order_d M A R A) (pp : Projection_d pairs A R X B p)
    (hm : fn h C A) (dm : Dmap_d C S C A R A h)
    (test : TestsRows M X B p S h k H) (col : Composite_d M J h I)
    (fl : fn L D X)
variable (reg : Regular_d M U T K B z) (pos : ∀ r, M.mem r X ↔ M.mem r K ∧ r ≠ z)
    (fk : fn k U K) (law : ∀ u i, ent u i k → Rpr_d U T U u i)
    (base : ∀ v x i, ent v x J → ent v i q → ent x i f)

include oc pr hb top ou pg nt enum onto sec hd high ox roof km comp pq view desc pp dm test col
  reg pos fk law base in
theoremₛ plan_correct (vi : ent v i q) (ia : ent i a L) (vy : ent v y I) (yj : ent y j p) : j = a := by
  obtain_dep ⟨x,vx,xy⟩ := (col _ _).mp vy
  obtain_dep ⟨u,iu,ua⟩ := (comp _ _).mp ia
  have low := ((point_map_iff Z ox roof).mp km).2
  have hj := ((pos _).mp (pp.1.output_mem_of_pairMember yj)).1
  have ha := fk.output_mem_of_pairMember ua
  have oj := (reg.1 _).mp hj
  have oa := (reg.1 _).mp ha
  have same (Γ) (gu : Generic_d M U T U Γ) :
      (∃ r, Γ r ∧ M.mem r j) ↔ ∃ r, Γ r ∧ M.mem r a := by
    obtain ⟨gg,pull⟩ := push_pointed Z ou gu hd high ox low
    let Ξ := Push_generic_d X B k Γ
    have lj := principal_push Z reg law pos fk gu
      (Ω := fun i => M.mem i K ∧ ∃ r, Γ r ∧ M.mem r i) (fun _ => Iff.rfl) j
    have ga : (∃ r, Γ r ∧ M.mem r a) ↔ Γ u := ropen_condition_hit_l zf ou
      (fk.input_mem_of_pairMember ua) (proper Z (fk.input_mem_of_pairMember ua))
      (law _ _ ua).2.1 (law _ _ ua).2.2 gu
    have gi : projected M D V g Γ i ↔ Γ u := by
      rw [← section_pull Z od sec gu]
      exact ⟨fun ⟨z,iz,gz⟩ => sec.1.1.2 _ _ _ iz iu ▸ gz,fun h => ⟨u,iu,h⟩⟩
    have sx := plan_column Z od oc pr (project_generic Z od pg gu) hb top ou pg nt enum onto pq
      view desc gu rfl hd high vx vi (base _ _ _ vx vi)
    exact (and_iff_right hj).symm.trans (lj.trans ((live_at Z pp yj).symm.trans
      ((survives_image Z pp gg dm ox low gu (fun _ => Iff.rfl) test xy).symm.trans
        (sx.trans (gi.trans ga.symm)))))
  have minimal : ∀ W, Ropen_d U T U W → M.mem d W → M.MemberSubset U W :=
    fun _ h dw x hx => h.2.1 d x hd ⟨hx,proper Z hx,high _ hx⟩ dw
  have le := ropen_countable_le_l zf ou enum onto hd (proper Z hd) hd minimal oj oa
    (fun _ h => (oj.1 _ h).1) (fun Γ gu _ => (same Γ gu).mp)
  have ge := ropen_countable_le_l zf ou enum onto hd (proper Z hd) hd minimal oa oj
    (fun _ h => (oa.1 _ h).1) (fun Γ gu _ => (same Γ gu).mpr)
  exact Z.1.eq_of_same_members _ _ fun x => ⟨le x,ge x⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
