import Formalizations.UniversalNull.MoveString
import Formalizations.UniversalNull.Cylinder
import Formalizations.UniversalNull.CohenGrid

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
variable (strings : ∀ p, M.mem p F ↔ Fn_d pairs w w Y p)
    (ext : ∀ p q, ent p q J ↔ M.mem p F ∧ M.mem q F ∧ M.MemberSubset q p)
    (sw : Swap_d pairs w σ)

include strings in
theoremₛ moved_mono (hs : M.mem s F) (ps : Moved_d M σ p s)
    (qt : Moved_d M σ q t) (pq : M.MemberSubset p q) : M.MemberSubset s t := by
  intro u hu
  obtain_dep ⟨j,y,uj⟩ := ((strings s).mp hs).1.1.1 u hu
  obtain_dep ⟨i,ij,v,vi,hv⟩ := (ps j y).mp ⟨u,uj,hu⟩
  obtain_dep ⟨v',vj,hv'⟩ := (qt j y).mpr ⟨i,ij,v,vi,pq v hv⟩
  exact (pairs).unique vj uj ▸ hv'

include hw strings ext sw in
theoremₛ move_strings :
    ∃ η, Aut_d M F J F η ∧ ∀ p q, ent p q η → Moved_d M σ p q := by
  obtainₛ η,ff,read := ⟪p ∈ F ↦ q ∈ F | q ∈ F ∧ moved_sat_l(σ,p,q)⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨q,hq,mv⟩ := move_string Z hw sw ((strings p).mp hp)
    exact ⟨q,(strings q).mpr hq,mv⟩
  case unique =>
    rintro p _ q r ⟨hq,eq⟩ ⟨hr,er⟩
    exact (show M.IsSetRelation pairs q from ((strings q).mp hq).1.1.1).eq_of_pairMember_iff
      Z.1 ((strings r).mp hr).1.1.1 (fun i y => (eq i y).trans (er i y).symm)
  have rev p q (pq : ent p q η) : ent q p η := by
    obtain_dep ⟨hp,hq,pm⟩ := (read p q).mp pq
    exact (read q p).mpr ⟨hq,hp,moved_reverse Z sw ((strings p).mp hp) pm⟩
  have mv p q (pq : ent p q η) := ((read p q).mp pq).2.2
  refine ⟨η,aut_of_bij_l Z.1 (KP.exists_pair kp)
    ⟨⟨ff,fun p q t pt qt => ff.1.2 t p q (rev p t pt) (rev q t qt)⟩,?_⟩ ?_ ?_,mv⟩
  · intro p hp
    obtain_dep ⟨q,hq,pq⟩ := ff.2.2 p hp
    exact ⟨q,hq,rev p q pq⟩
  · intro p q s t ps qt
    have hp := ff.input_mem_of_pairMember ps
    have hq := ff.input_mem_of_pairMember qt
    have hs := ff.output_mem_of_pairMember ps
    have ht := ff.output_mem_of_pairMember qt
    rw [ext p q,ext s t]
    exact ⟨fun h => ⟨hs,ht,moved_mono Z strings ht (mv q t qt) (mv p s ps) h.2.2⟩,
      fun h => ⟨hp,hq,moved_mono Z strings hq (mv t q (rev q t qt)) (mv s p (rev p s ps)) h.2.2⟩⟩
  intro p q pq
  exact ⟨fun e => (proper Z (ff.input_mem_of_pairMember pq) e).elim,
    fun e => (proper Z (ff.output_mem_of_pairMember pq) e).elim⟩

include hw strings ext in
theoremₛ move_compatible (hp : M.mem p F) (hq : M.mem q F) :
    ∃ η, Aut_d M F J F η ∧ ∃ s r, ent p s η ∧ M.mem r F ∧ ent r s J ∧ ent r q J := by
  obtain_dep ⟨i,hi,bi⟩ := finite_coords Z hw ((strings p).mp hp)
  obtain_dep ⟨j,hj,bj⟩ := finite_coords Z hw ((strings q).mp hq)
  obtain_dep ⟨n,hn,ni,nj⟩ := join_nat Z hw hi hj
  obtain_dep ⟨σ,sw,away⟩ := fresh_swap Z hw hn
  obtain_dep ⟨η,aut,mv⟩ := move_strings Z hw strings ext sw
  obtain_dep ⟨s,ps⟩ := aut.total p hp
  have hs := (aut.domain p s ps).2
  obtain_dep ⟨r,pr,sr,qr⟩ := ZF.fn_union_l pairs zf hw ((strings s).mp hs)
    ((strings q).mp hq) (by
      intro v y z vy vz
      obtain_dep ⟨u,uv,uy⟩ := (mv p s ps v y).mp vy
      exact (away u (ni u (bi u y uy)) v uv (nj v (bj v z vz))).elim)
  have hr := (strings r).mpr pr
  exact ⟨η,aut,s,r,ps,hr,(ext r s).mpr ⟨hr,hs,sr⟩,(ext r q).mpr ⟨hr,hq,qr⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
