import Formalizations.UniversalNull.PrefixChart
import Formalizations.UniversalNull.IdleFibre

/-! The chart of a single key cell attaches just one prefix. Thus the tail parameter is the original fair input used for normalized integration. -/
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
open Forest Insertion RandomInput Prefix Support
variable {Ω : M.Domain}
variable (small : fin Ω) (cart : prod X w P) (fam : Family_d pairs w P X F)
    (left : CellRow_d pairs w P Ω Q) (right : CellRow_d pairs w P Ω O)

include hw py in
theoremₛ cell_as_tube (cell : KeyCell_d pairs w P A) :
    ∃ r a, M.mem r w ∧ M.mem a P ∧ Tube_d M P r a A := by
  obtain_dep ⟨k,hk,m,hm,d,hd,tube'⟩ := cell
  obtain_dep ⟨n,sn,hn⟩ := hw.1.2 _ hk
  obtain_dep ⟨a,ha,da⟩ := Prefix.attach Z hw py hn k d
  have wo := hw.isOrdinal kp
  obtain_dep ⟨r,add,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hm)
  refine ⟨r,a,ZF.ordinalAddition_mem_omega zf pairs hw hn hm add,ha,?_⟩
  intro y
  rw [tube' y]
  constructor
  · rintro ⟨hy,x,_,⟨j,_,sj,xy⟩,ag⟩
    have eq := Z.1.eq_of_same_members j n (fun i => (sj i).trans (sn i).symm)
    subst j
    exact ⟨hy,(Prefix.agreement Z hw hn hm add da xy).mp ag⟩
  rintro ⟨hy,ag⟩
  have eq : Agree_d M n k y := by
    intro i hi
    have ir := ZF.ordinalAddition_left_member_mem_value zf pairs (wo.mem hn) (wo.mem hm) hi add
    exact (da.1 _ hi).trans (ag _ ir)
  obtain_dep ⟨x,hx,xy⟩ := Prefix.strip Z hw py eq
  exact ⟨hy,x,hx,⟨n,hn,sn,xy⟩,(Prefix.agreement Z hw hn hm add da xy).mpr ag⟩

include hw py in
theoremₛ cell_chart (cell : KeyCell_d pairs w P A) :
    ∃ n a l g, M.mem a P ∧ PrefixChart_d pairs w P n a A l l A g ∧
      ∀ x y, ent x y g ↔ M.mem x P ∧ M.mem y P ∧ Attach_d pairs w n a x y := by
  obtain_dep ⟨n,a,hn,ha,cap⟩ := cell_as_tube Z hw py cell
  obtain_dep ⟨l,aut,read⟩ := aut_id_l zf P P P
  have id x y : ent x y l ↔ M.mem x P ∧ x = y :=
    (read x y).trans (and_congr Iff.rfl eq_comm)
  have adm := admissible_id Z (w := w) (aut_bij_l Z.1 (KP.exists_pair kp) aut).1.1 id
  have sub := (clopen_tube hn cap).1
  have pre : Pre_d M P l A A := by
    intro x
    refine ⟨fun hx => ⟨sub x hx,x,hx,(id _ _).mpr ⟨sub x hx,rfl⟩⟩,?_⟩
    rintro ⟨_,y,hy,xy⟩
    exact ((read _ _).mp xy).2 ▸ hy
  obtain_dep ⟨g,chart⟩ := prefix_chart Z hw py hn cap adm pre sub
  refine ⟨n,a,l,g,ha,chart,?_⟩
  obtain_dep ⟨_,_,_,_,_,_,law⟩ := chart
  intro x y
  rw [law]
  constructor
  · rintro ⟨hx,u,hu,xu,uy⟩
    obtain rfl := ((id _ _).mp uy).2
    exact ⟨hx,hu,xu⟩
  exact fun ⟨hx,hy,xy⟩ => ⟨hx,y,hy,xy,(id _ _).mpr ⟨hy,rfl⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
