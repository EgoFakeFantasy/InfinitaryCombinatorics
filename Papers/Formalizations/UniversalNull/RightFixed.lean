import Formalizations.UniversalNull.RightGenerators
import Formalizations.UniversalNull.ActionGeneration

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
variable (pr : Ordinary_d pairs D V F J C S)
    (ordC : Cond_order_d M C S C)
    (pf : Projection_d pairs C S D V f) (pg : Projection_d pairs C S F J g)
    (co : Coords_d M C f g) (big : Regular_d M C S A R z)
    (alg : BooleanZF.Cba_d pairs A R z) (left : Image_d M A f B) (right : Image_d M A g U)
local_alias "openAt" => fun X => (big.1 X).mp
local_alias "leAt" => big.2.2
local_alias "bounds" => BooleanZF.meet_bounds_d pairs alg.order
local_alias "step" => alg.order.trans
local_alias "meet" => BooleanZF.Meet_d pairs A R
open Support

include co big left in
theoremₛ shift_fixes (hx : M.mem x B) (sh : Shift_d pairs h t F J C S A R) : ent x x h := by
  obtain_dep ⟨_,_,η,_,_,l,_,_,_,_,_,al,act,lift⟩ := sh
  obtain ⟨xa,sat⟩ := (left x).mp hx
  apply write_motion Z al lift big xa xa
  intro c d cd
  obtain_dep ⟨hc,a,p,q,cp,dq,_⟩ := (act c d).mp cd
  have ca := (co.1 c a).mpr ⟨hc,p,cp⟩
  have da := (co.1 d a).mpr ⟨(al.domain c d cd).2,q,dq⟩
  exact ⟨sat c d a ca da,sat d c a da ca⟩

include pr ordC co big in
theoremₛ shifts_saturate (hx : M.mem x A)
    (sh : ∀ p, M.mem p F → ∀ q, M.mem q F → ∃ h t,
      ent x x h ∧ KPair_d M t p q ∧ Shift_d pairs h t F J C S A R) :
    Saturated_d M f x := by
  intro c d a ca da cx
  obtain_dep ⟨hc,p,cp⟩ := (co.1 c a).mp ca
  obtain_dep ⟨hd,j,dj⟩ := (co.1 d a).mp da
  obtain_dep ⟨a',_,p',hp,cp'⟩ := (pr.1 c).mp hc
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M cp cp'
  have ox := (big.1 x).mp hx
  apply ox.2.2 d hd (proper Z hd)
  intro u ud
  obtain_dep ⟨b,hb,q,hq,uq⟩ := (pr.1 u).mp ud.1
  obtain_dep ⟨h,t,xx,tq,p',q',η,s,r,l,tq',ps,hr,rs,rq,al,act,lift⟩ := sh p hp q hq
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tq tq'
  obtain_dep ⟨v,vs⟩ := (pairs).total a s
  have cv := (act c v).mpr ⟨hc,a,p,s,cp,vs,ps⟩
  have vx := (read_motion Z al lift xx cv).mp cx
  have hv := (al.domain c v cv).2
  have ba := ((coord uq dj).mp ((pr.2 u d).mp ud.2.2).2.2).1
  obtain_dep ⟨y,yr⟩ := (pairs).total b r
  have hy := (pr.1 y).mpr ⟨b,hb,r,hr,yr⟩
  have yv := (pr.2 y v).mpr ⟨hy,hv,(coord yr vs).mpr ⟨ba,rs⟩⟩
  have bb := ((coord yr yr).mp ((pr.2 y y).mp (ordC.refl y hy)).2.2).1
  have yu := (pr.2 y u).mpr ⟨hy,ud.1,(coord yr uq).mpr ⟨bb,rq⟩⟩
  exact ⟨y,⟨hy,proper Z hy,yu⟩,ox.2.1 v y hv ⟨hy,proper Z hy,yv⟩ vx⟩

include hw pr ordC co big left in
theoremₛ right_fixed (small : card F w)
    (hom : ∀ p, M.mem p F → ∀ q, M.mem q F →
      ∃ η, Aut_d M F J F η ∧ ∃ s r, ent p s η ∧ M.mem r F ∧ ent r s J ∧ ent r q J) :
    ∃ G, card G w ∧ AutGroup_d M A R G ∧ Action_d pairs A R G B := by
  obtain_dep ⟨X,sx,gens,moves⟩ := right_generators Z hw pr ordC big small hom
  obtain_dep ⟨G,sg,sub,grp,keeps⟩ := countable_group Z hw sx (fun h hh => (gens h hh).1)
  refine ⟨G,sg,grp,action_of_group Z grp ?_⟩
  intro x
  constructor
  · intro hx
    have xa := ((left x).mp hx).1
    refine ⟨xa,fun g hg => keeps g hg x xa ?_⟩
    intro h hh
    obtain_dep ⟨t,sh⟩ := (gens h hh).2
    exact shift_fixes Z co big left hx sh
  rintro ⟨xa,fix⟩
  refine (left x).mpr ⟨xa,shifts_saturate Z pr ordC co big xa ?_⟩
  intro p hp q hq
  obtain_dep ⟨h,t,hh,pq,sh⟩ := moves p hp q hq
  exact ⟨h,t,fix h (sub h hh),pq,sh⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
