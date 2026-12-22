import Formalizations.UniversalNull.LiftMeets
import Formalizations.UniversalNull.FailureMajority
import Formalizations.UniversalNull.RandomSwap
import Formalizations.UniversalNull.StageColumnsSection

/-! A positive limsup follows by testing the directed family of tail
failures on one box. The swap restores the requested order of the two inputs. -/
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
open Forest Insertion Samples
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
open Prefix
variable (part₂ : PositivePart_d M D₂ V₂ z I₂ J₂)
variable {Γ Γ₂ : M.Domain} (box : DyadicBox_d M w P H₁)
    (move : ∀ σ γ p, ent σ γ Γ → ent q p γ →
      ∃ τ X', ent σ τ Γ₂ ∧ ent X X' τ ∧ M.mem X' I ∧
        ∀ a, M.mem a B → ent a p R → HasMajority_d M B R b w X' H₁ a)

include hw py onto bs stage part stage₂ split part₂ box move in
theoremₛ tail_swap (hu : M.mem u I)
    (hits : TailHits_d pairs w P D V Φ Ψ I L O o e Γ q u) :
    ∃ Y, M.mem Y I₂ ∧ TailHits_d pairs w P D₂ V₂ Φ₂ Ψ₂ I₂ L O o e Γ₂ X Y := by
  obtain_dep ⟨g,s,path,hom,bij,left,right⟩ := random_swap Z hw py enum onto bs stage part stage₂ split
  obtain_dep ⟨π,sec⟩ := stage_columns_section Z stage bs part
  have one := stage
  have two := stage₂
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_,_,map,_⟩ := one
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg₂,_,_,map₂,cols,_⟩ := two
  have bs₂ : BooleanStage_d pairs I J := ⟨D,V,z,alg,part⟩
  obtain_dep ⟨π₂,sec₂⟩ := stage_columns_section Z stage₂ bs₂ part₂
  apply Classical.byContradiction
  intro none
  obtain_dep ⟨Z₀,Z₁,d,hz,zz,⟨n,hn,fail⟩,hd,du,wit⟩ :=
    failure_majority Z hw py enum onto stage₂ part₂ hom bij none hu box
  obtain_dep ⟨r,hr,rd,m,hm,nm,Q,σ,γ,p,y,U,v,fq,send,sg,qp,pc,ry,ev,uv,rv⟩ :=
    hits n hn d hd ((part.2 _ _).mp du).2.2
  obtain_dep ⟨τ,X',st,xx,hx,maj⟩ := move σ γ p sg qp
  obtain_dep ⟨a,ha,ra⟩ := sec.1.1.2.2 _ hr
  have ap := (sec.2.2.2 _ _ _ _ ra pc).mp ((part.2 _ _).mpr
    ⟨hr,sec.2.1.output_mem_of_pairMember pc,ry⟩)
  obtain_dep ⟨x,_,gx⟩ := path.1.function.2.2 _ ((part.1 _).mp hx).1
  obtain_dep ⟨i,hi,ri⟩ := cols.2.2 _ hr
  obtain_dep ⟨t,ht,tz,tx,ti⟩ := lift_meets Z hw py enum onto stage₂ part₂ stage path sec gx box
    ra ri (maj a ha ap) hz hd ((part.2 _ _).mpr ⟨hr,hd,rd⟩) wit
  obtain_dep ⟨j,_,xj⟩ := cols.2.2 _ hx
  have hr' := (part.1 _).mp hr
  have hv : M.mem v I := (part.1 _).mpr ⟨(map.2 _ _ uv).2.1,fun h =>
    hr'.2 (alg.order.antisymm _ _ hr'.1 alg.bot_mem (h ▸ rv) (alg.bot_le _ hr'.1))⟩
  obtain_dep ⟨l,hl,vl⟩ := cols.2.2 _ hv
  have il := (sec₂.2.2.2 _ _ _ _ (sec₂.2.2.1 _ _ ri) vl).mpr
    ((part.2 _ _).mpr ⟨hr,hv,rv⟩)
  obtain_dep ⟨b',_,ub⟩ := map₂.1 _ (map.2 _ _ uv).1
  obtain_dep ⟨a',ha',ta⟩ := hom.function.2.2 _ ((part₂.1 _).mp ht).1
  have nz : a' ≠ z := fun h => ((part₂.1 _).mp ht).2 (bij.1.2 _ _ _ ta (by rw [h]; exact hom.zero))
  have mono {u v y d} (uy : ent u y s) (vd : ent v d s) (uv : ent u v V₂) : ent y d V₂ :=
    hom.toBh_d.mono_l pairs alg₂.toBoolean_d alg₂.toBoolean_d uy vd uv
  exact fail a' ((part₂.1 _).mpr ⟨ha',nz⟩) (mono ta zz tz) m hm nm Q σ τ X' j U b'
    fq send st xx xj (mono ta (left _ _ _ gx xj) tx) ev ub
    (mono ta (right _ _ _ _ uv vl ub)
      (alg₂.order.trans _ _ _ ((part₂.1 _).mp ht).1 hi hl ti ((part₂.2 _ _).mp il).2.2))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
