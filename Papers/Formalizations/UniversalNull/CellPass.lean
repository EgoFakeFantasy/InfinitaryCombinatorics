import Formalizations.UniversalNull.PrefixTailLimit
import Formalizations.UniversalNull.ExtendedCylinder
import Formalizations.UniversalNull.UnaryAction

/-! A pass from one cell to another copies the entire payload beyond
the specified words. This also controls the tail of the unary input. -/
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
variable (hw : M.IsOmega w) (py : pow P w)

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate CellPass_d / cellPass_m (w P f A B) in M using I₀ :=
  ⟪∃ k ∈ w, ∃ l ∈ w, ∃ n ∈ w, ∃ m ∈ w, ∃ a b,
    keyTube_sat_l(w,P,k,n,a,A) ∧ keyTube_sat_l(w,P,l,m,b,B) ∧
    carries_sat_l(w,P,f,k,n,a,l,m,b)⟫
end

theoremₛ reverse_pass (rev : ∀ k x l y, Point_d M g k x l y ↔ Point_d M f l y k x)
    (pass : CellPass_d pairs w P f A B) : CellPass_d pairs w P g B A := by
  obtain_dep ⟨k,hk,l,hl,n,hn,m,hm,a,b,ca,cb,send⟩ := pass
  refine ⟨l,hl,k,hk,m,hm,n,hn,b,a,cb,ca,?_⟩
  rintro x hx y hy ⟨t,ht,tx,ty⟩
  exact (rev _ _ _ _).mpr (send y hy x hx ⟨t,ht,ty,tx⟩)

include hw py

theoremₛ idle_pass (hk : M.mem k w) (hn : M.mem n w) (cell : KeyTube_d pairs w P k n d A)
    (idle : ∀ x, M.mem x P → Agree_d M n d x → Point_d M f k x k x) :
    CellPass_d pairs w P f A A := by
  refine ⟨k,hk,k,hk,n,hn,n,hn,d,d,cell,cell,?_⟩
  rintro x hx y hy ⟨t,_,tx,ty⟩
  exact (Prefix.unique Z hw py hn hx hy tx ty) ▸ idle x hx tx.1

theoremₛ pass_action (fp : Pieces_d pairs w P X N f) (act : UnaryAction_d pairs w P f g)
    (pass : CellPass_d pairs w P f A B) :
    (∀ x y, M.mem x A → ent x y g → M.mem y B) ∧ TailMap_d M w A g := by
  obtain_dep ⟨k,hk,l,hl,n,hn,m,hm,a,b,ca,cb,send⟩ := pass
  have take x y (hx : M.mem x A) (xy : ent x y g) :
      ∃ u, M.mem u P ∧ ∃ v, M.mem v P ∧ Unary_d pairs w k u x ∧ Unary_d pairs w l v y ∧
        Replaces_d pairs w P n a m b u v := by
    obtain_dep ⟨xp,u,hu,ux,ag⟩ := (ca x).mp hx
    obtain_dep ⟨t,ht,tu⟩ := strip Z hw py ag
    obtain_dep ⟨v,hv,tv⟩ := attach Z hw py hm b t
    obtain_dep ⟨z,hz,vz⟩ := unary_make Z hw py hl v
    have rep : Replaces_d pairs w P n a m b u v := ⟨t,ht,tu,tv⟩
    have xz := send_code Z hw py fp act xp hz hk hl hu hv ux vz (send u hu v hv rep)
    obtain rfl := act.1.1.2 x y z xy xz
    exact ⟨u,hu,v,hv,ux,vz,rep⟩
  constructor
  · intro x y hx xy
    obtain_dep ⟨_,_,v,hv,_,vy,_,_,_,tv⟩ := take x y hx xy
    exact (cb y).mpr ⟨act.1.output_mem_of_pairMember xy,v,hv,vy,tv.1⟩
  intro r hr
  have wo := hw.isOrdinal kp
  obtain_dep ⟨i,mi,_⟩ := ZF.ordinalAddition_existsUnique zf pairs m (wo.mem hr)
  have hi := ZF.ordinalAddition_mem_omega zf pairs hw hm hr mi
  obtain_dep ⟨s,sl,hs⟩ := hw.1.2 l hl
  obtain_dep ⟨j,sj,_⟩ := ZF.ordinalAddition_existsUnique zf pairs s (wo.mem hi)
  refine ⟨j,ZF.ordinalAddition_mem_omega zf pairs hw hs hi sj,?_⟩
  intro x hx y hy eq u v xu yv
  obtain_dep ⟨x',hx',u',hu',ux,uu,t,ht,tx,tu⟩ := take x u hx xu
  obtain_dep ⟨y',hy',v',hv',uy,uv,r',hr',ry,rv⟩ := take y v hy yv
  have e := unary_strip Z hw py hr hx' hy' ux uy eq
  have e' := tail_strip Z hw py hn hr ht hr' tx ry e
  exact unary_attach Z hw py (act.1.output_mem_of_pairMember xu)
    (act.1.output_mem_of_pairMember yv) hs sl hi sj uu uv
    (tail_attach Z hw py hm hr mi hu' hv' tu rv e')

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
