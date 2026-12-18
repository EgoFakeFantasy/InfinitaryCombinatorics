import RandomPivotName

/-! Verifying a dense-set hit for the very same name that bounds the mixed list. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
/-- The name from the maximum principle satisfies the ordinary
proper-iteration move, and the whole list remains below it.
Choosing a second name for the dense hit would lose that link. -/
theoremₛ pivot_move (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M α B R b) (link : Row_link_d pairs α B R D V)
    (quot : Row_quot_d pairs α B b D N K) (name : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K) (nt : Name_d M B θ)
    (prepared : PreparedList Z w b B R D V Q N i Y m τ θ)
    (env : Env M 0) (pivot : Pivot_d (M := M) lead env b B R m i τ θ σ) :
    Mem_force_d M B R B m σ K ∧ Valid Z w b B R D V Q N m σ θ ∧
      ∃ ν η, Check_d M b V ν ∧ Check_d M b Y η ∧
        Mem_force_d M B R B m σ η ∧ Rel_force_d M B R B ν m σ τ := by
  obtain_dep ⟨ν,cv,nv,_⟩ := zf_check_l M zf row.base V
  obtain_dep ⟨η,cy,ny,_⟩ := zf_check_l M zf row.base Y
  let ρ := row_dense_env_l K η ν τ
  have names : ∀ i, Name_d M B (ρ.bound i) :=
    Fin.cases name (Fin.cases nv (Fin.cases ny (fun _ => quot.1)))
  have nz : m ≠ B := fun h => KP.mem_irrefl_d kp B (h ▸ hit.1)
  have law : Forces_d M B R B row_dense_s.code.erase (ρ.push σ) m := by
    apply forces_countable_l row.order zf enum onto row_dense_s.code.erase
      row_dense_s.code.closed _ (Fin.cases pivot.1 names) hit.1 nz
    intro G gen gm ξ val
    have ez := preserves_zfc_l row.order Z gen
    obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order zf gen (gen.upward m b gm row.base (row.top m hit.1))
    obtain_dep ⟨t,_,_,vt⟩ := read_quotient Z row link quot name hit gen gm e chk
    obtain_dep ⟨F,vf⟩ := name_value_l (R := R) (z := B) (U := G) nt
    obtain_dep ⟨r,rn,hr,rt,ry,eq,_⟩ := pivot_value Z row env pivot prepared gen gm ez e chk vt vf (val 0)
    obtain_dep ⟨a,ha,rest⟩ := link.restrict r hr.1
    have ga := (active_iff Z link gen hr.1 ha rest).mp hr
    have kv : Qval_d M B R B G K (ξ.bound 4) := val 4
    change Formula.satisfies ξ (.conj (.mem .newest (.bound 4))
      (.conj (.mem .newest (.bound 3)) (entry_m .newest (.bound 1) (.bound 2))))
    simp only [Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,entry_sat_l _ ez.1]
    change ξ.bound 0 ∈ ξ.bound 4 ∧ ξ.bound 0 ∈ ξ.bound 3 ∧ Entry_d _ (ξ.bound 0) (ξ.bound 1) (ξ.bound 2)
    rw [eq,qval_unique_l (val 1) vt,qval_unique_l (val 2) (chk V ν cv),qval_unique_l (val 3) (chk Y η cy)]
    exact ⟨(row_quot_value_l zf row.order gen quot kv e chk _).mpr ⟨r,a,hr.1,rn,rest,ga,rfl⟩,
      (image_member_l e inj all).mpr ry,(image_entry_iff_l e inj all (KP.exists_pair kp) ez.1 r t V).mp rt⟩
  obtain ⟨mem,rest⟩ := (forces_conj_l (.mem .newest (.bound 4))
    (.conj (.mem .newest (.bound 3)) (entry_m .newest (.bound 1) (.bound 2))) (ρ.push σ) m).mp law
  obtain ⟨task,le⟩ := (forces_conj_l (.mem .newest (.bound 3))
    (entry_m .newest (.bound 1) (.bound 2)) (ρ.push σ) m).mp rest
  refine ⟨(forces_mem_l Z.1 .newest (.bound 4) (ρ.push σ) m).mp mem,⟨nt,?_⟩,ν,η,cv,cy,
    (forces_mem_l Z.1 .newest (.bound 3) (ρ.push σ) m).mp task,
    (force_entry_l Z.1 (ρ.push σ) m .newest (.bound 1) (.bound 2)).mp le⟩
  intro G gen gm L ez e chk r vr F vf
  obtain ⟨_,inj⟩ := check_info Z row gen (gen.upward m b gm row.base (row.top m hit.1)) e chk
  obtain_dep ⟨t,_,_,vt⟩ := read_quotient Z row link quot name hit gen gm e chk
  obtain_dep ⟨p,_,_,_,_,eq,list⟩ := pivot_value Z row env pivot prepared gen gm ez e chk vt vf vr
  exact (inj eq).symm ▸ list

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
