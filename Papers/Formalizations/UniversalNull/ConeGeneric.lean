import Formalizations.UniversalNull.SectionExtension
import Formalizations.UniversalNull.PartAdjunction
import YesMetaZFC.Model.Forcing.Boolean.DenseExtension

/-! A generic on an interval of a positive part generates a generic on the whole order. The inclusion is dense below the interval top. -/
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
open Forest Insertion BooleanZF
variable (ord : Cond_order_d M D R D) (oc : Cond_order_d M C S C)
    (hu : M.mem u D)
    (cone : ∀ p, M.mem p C ↔ M.mem p D ∧ ent p u R)
    (le : ∀ p q, ent p q S ↔ M.mem p C ∧ M.mem q C ∧ ent p q R)
    {Ω : M.Domain → Prop} (gen : Generic_d M C S C Ω)
local_alias "largeG" => ConeUp M D R Ω

def ConeUp (M : Structure.{u}) (D R : M.Domain) (Ω : M.Domain → Prop) (x : M.Domain) :=
  M.mem x D ∧ ∃ p, Ω p ∧ Entry_d M p x R

include Z ord hu cone le gen in
theoremₛ cone_generic : Generic_d M D R D largeG := by
  have old p (gp : Ω p) := ((cone p).mp (gen.proper _ gp).1).1
  have keep p (gp : Ω p) : (largeG) p := ⟨old _ gp,p,gp,ord.refl _ (old _ gp)⟩
  refine ⟨fun _ h => ⟨h.1,Insertion.proper Z h.1⟩,?_,?_,?_,?_⟩
  · obtain_dep ⟨p,gp⟩ := gen.inhabited
    exact ⟨p,keep _ gp⟩
  · rintro p q ⟨hp,i,gi,ip⟩ hq pq
    exact ⟨hq,i,gi,ord.trans _ _ _ (old _ gi) hp hq ip pq⟩
  · rintro p q ⟨hp,i,gi,ip⟩ ⟨hq,j,gj,jq⟩
    obtain_dep ⟨r,gr,ri,rj⟩ := gen.directed _ _ gi gj
    exact ⟨r,keep _ gr,ord.trans _ _ _ (old _ gr) (old _ gi) hp ((le _ _).mp ri).2.2 ip,
      ord.trans _ _ _ (old _ gr) (old _ gj) hq ((le _ _).mp rj).2.2 jq⟩
  rintro p ⟨hp,i,gi,ip⟩ E dense
  obtain_dep ⟨q,gq,hq⟩ := gen.meets i gi E (by
    intro j ji
    obtain ⟨hj,ju⟩ := (cone _).mp ji.1
    have jp := ord.trans _ _ _ hj (old _ gi) hp ((le _ _).mp ji.2.2).2.2 ip
    obtain_dep ⟨q,qj,qe⟩ := dense j ⟨hj,Insertion.proper Z hj,jp⟩
    have qc := (cone _).mpr ⟨qj.1,ord.trans _ _ _ qj.1 hj hu qj.2.2 ju⟩
    exact ⟨q,⟨qc,Insertion.proper Z qc,(le _ _).mpr ⟨qc,ji.1,qj.2.2⟩⟩,qe⟩)
  exact ⟨q,keep _ gq,hq⟩

include Z ord hu cone le in
theoremₛ cone_map : ∃ L, Reg_map_d M C S C D R D L ∧
    ∀ x y, ent x y L ↔ M.mem x C ∧ y = x := by
  obtainₛ L,_id,law := ⟪p ∈ C ↦ y ∈ C | y = p⟫ using pairs
  have sub p (hp : M.mem p C) := ((cone p).mp hp).1
  have down p q (hp : M.mem p D) (hq : M.mem q C) (pq : ent p q R) :=
    (cone p).mpr ⟨hp,ord.trans _ _ _ hp (sub _ hq) hu pq ((cone _).mp hq).2⟩
  refine ⟨L,⟨fun p hp _ => ⟨p,(law _ _).mpr ⟨hp,rfl⟩⟩,?_,?_,?_,?_⟩,law⟩
  · intro p x px
    obtain ⟨hp,rfl⟩ := (law _ _).mp px
    exact ⟨hp,Insertion.proper Z hp,sub _ hp,Insertion.proper Z (sub _ hp)⟩
  · intro p q x y px qy pq
    obtain ⟨_,rfl⟩ := (law _ _).mp px
    obtain ⟨_,rfl⟩ := (law _ _).mp qy
    exact ((le _ _).mp pq).2.2
  · rintro p q x y px qy ⟨r,rp,rq⟩
    obtain ⟨hp,rfl⟩ := (law _ _).mp px
    obtain ⟨hq,rfl⟩ := (law _ _).mp qy
    have hr := down _ _ rp.1 hp rp.2.2
    exact ⟨r,⟨hr,Insertion.proper Z hr,(le _ _).mpr ⟨hr,hp,rp.2.2⟩⟩,(le _ _).mpr ⟨hr,hq,rq⟩⟩
  intro x hx _ p y py xy
  obtain ⟨hp,rfl⟩ := (law _ _).mp py
  have xc := down _ _ hx hp xy
  refine ⟨x,xc,Insertion.proper Z xc,?_⟩
  intro q t qt qx
  obtain ⟨hq,rfl⟩ := (law _ _).mp qt
  exact ⟨_,⟨sub _ hq,Insertion.proper Z (sub _ hq),((le _ _).mp qx).2.2⟩,ord.refl _ (sub _ hq)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
