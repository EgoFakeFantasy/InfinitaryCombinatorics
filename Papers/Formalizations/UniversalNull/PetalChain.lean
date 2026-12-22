import Formalizations.UniversalNull.PetalDelta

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

theoremₛ contains_successor (sc : M.IsCardinalSuccessor pairs c k) (big : ¬ card A k) :
    card c A := by
  obtain_dep ⟨ν,cardν⟩ := ZFC.cardinal_rep_l pairs Z A
  obtain_dep ⟨f,hf⟩ := cardν.2
  rcases KP.ordinal_trichotomy_l kp sc.1.1 cardν.1.1 with eq | lt | gt
  · exact ⟨f,eq.symm ▸ hf.1⟩
  · exact CantorMass.trans Z (inc Z (cardν.1.1.transitive.memberSubset lt)) ⟨f,hf.1⟩
  obtain_dep ⟨g,hg⟩ := cardν.2.symm zf pairs
  exact (big (CantorMass.trans Z ⟨g,hg.1⟩ (ZF.cardinal_succ_bound_l pairs zf sc gt))).elim

variable (M : Structure.{u}) in
set_predicate OrderedPetals_d / orderedPetals_m (c X Y) in M :=
  ⟪∃ δ ∈ c, ∃ q ∈ δ, X ⊆ δ ∧ ∀ u, (u ∈ q ∧ u ∈ X) ↔ (u ∈ δ ∧ u ∈ Y)⟫

theoremₛ petal_chain (hw : M.IsOmega w) (ia : M.IsInfiniteCardinal pairs w a)
    (sk : Ground.Level_d pairs a k) (sc : M.IsCardinalSuccessor pairs c k)
    (pw : pow W c) (fs : fn S B W) (fl : fn L B k)
    (size : ∀ p X, ent p X S → card X a)
    (combine : ∀ p q X Y b, ent p X S → ent q Y S → ent p b L → ent q b L →
      OrderedPetals_d M c X Y → Cmp_d M B R B p q) : Ccc_d M pairs k B R B := by
  intro A anti
  apply Classical.byContradiction
  intro big
  obtain_dep ⟨f,hf⟩ := contains_successor Z sc big
  have fb : fn f c B := by
    refine ⟨hf.1.1,hf.1.2.1,?_⟩
    intro i hi
    obtain_dep ⟨p,hp,ip⟩ := hf.1.2.2 i hi
    exact ⟨p,(anti.1 p hp).1,ip⟩
  obtainₛ T,ft,ts := ⟪S ∘ f⟫ via fb, fs
  obtainₛ J,fj,jl := ⟪L ∘ f⟫ via fb, fl
  obtain_dep ⟨δ,E,b,dc,db,⟨Y,dy,root⟩,more⟩ := petal_reservoir Z hw ia sk sc pw ft fj (by
    intro i X ix
    obtain_dep ⟨_,p,_,px⟩ := (ts i X).mp ix
    exact size p X px)
  have sub : M.MemberSubset E δ := fun x hx => ((root x).mp hx).1
  obtain_dep ⟨_,q,dq,qy⟩ := (ts δ Y).mp dy
  have ea := CantorMass.trans Z (inc Z (show M.MemberSubset E Y from
    fun x hx => ((root x).mp hx).2)) (size q Y qy)
  obtain_dep ⟨r,rd,_,i,id,nr,ib,X,ix,xd,agree⟩ := more E sub ea
  obtain_dep ⟨_,p,ip,px⟩ := (ts i X).mp ix
  have colour j t (jt : ent j t f) (jb : ent j b J) : ent t b L := by
    obtain_dep ⟨_,u,ju,ub⟩ := (jl j b).mp jb
    exact fb.1.2 j u t ju jt ▸ ub
  have compat := combine p q X Y b px qy (colour i p ip ib) (colour δ q dq db)
    ⟨δ,dc,r,rd,xd,fun x => (agree x).symm.trans (root x)⟩
  have eq := anti.2 p q (hf.1.output_mem_of_pairMember ip) (hf.1.output_mem_of_pairMember dq) compat
  exact KP.mem_irrefl_d kp δ (hf.2 i δ q (eq ▸ ip) dq ▸ id)

theoremₛ petal_size (hw : M.IsOmega w) (ia : M.IsInfiniteCardinal pairs w a)
    (sk : Ground.Level_d pairs a k) (sc : Ground.Level_d pairs k c)
    (pw : pow W c) (fs : fn S B W) (fl : fn L B k)
    (size : ∀ p X, ent p X S → card X a)
    (unique : ∀ p q X b, ent p X S → ent q X S → ent p b L → ent q b L → p = q) : card B c := by
  have ak := inc Z (sk.1.1.1.transitive.memberSubset sk.1.2.1)
  have kc := inc Z (sc.1.1.1.transitive.memberSubset sc.1.2.1)
  have ic : M.IsInfiniteCardinal pairs w c :=
    ⟨sc.1.1,CantorMass.trans Z ia.2 (CantorMass.trans Z ak kc)⟩
  obtainₛ A,ran := ⟪ranₛ(S)⟫
  have ac := small_subsets Z hw ic sc ak (CantorMass.refl Z c) (A := A) (by
    intro X hx
    obtain_dep ⟨p,px⟩ := (ran X).mp hx
    exact ⟨(pw X).mp (fs.output_mem_of_pairMember px),size p X px⟩)
  obtainₛ T,prod' := ⟪A × k⟫ using pairs
  obtainₛ f,ff,read := ⟪p ∈ B ↦ t ∈ T | ∃ X b,
    entry_sat_l(p,X,S) ∧ entry_sat_l(p,b,L) ∧ kpair_sat_l(t,X,b)⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨X,_,px⟩ := fs.2.2 p hp
    obtain_dep ⟨b,_,pb⟩ := fl.2.2 p hp
    obtain_dep ⟨t,tx⟩ := (pairs).total X b
    exact ⟨t,X,b,px,pb,tx⟩
  case unique =>
    rintro p _ t u ⟨X,b,px,pb,tx⟩ ⟨Y,d,py,pd,uy⟩
    obtain rfl := fs.1.2 p X Y px py
    obtain rfl := fl.1.2 p b d pb pd
    exact (pairs).unique tx uy
  case bound =>
    rintro p t _ ⟨X,b,px,pb,tx⟩
    exact (prod' t).mpr ⟨X,(ran X).mpr ⟨p,px⟩,b,fl.output_mem_of_pairMember pb,tx⟩
  refine CantorMass.trans Z ⟨f,ff,?_⟩ (ZF.infinite_product_l pairs zf hw ic ac kc prod')
  intro p q t pt qt
  obtain_dep ⟨_,X,b,px,pb,tx⟩ := (read p t).mp pt
  obtain_dep ⟨_,Y,d,qy,qd,ty⟩ := (read q t).mp qt
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tx ty
  exact unique p q _ _ px qy pb qd

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
