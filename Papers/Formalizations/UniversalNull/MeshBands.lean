import Formalizations.UniversalNull.MeshOrder

/-! Read the existing frequency predicates in the ordered semiring
of internal finite cardinals. Upper endpoints of bands are closed. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} {Z : M.Models ZFC}
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}

variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {hw : M.IsOmega w}
namespace Mesh

theorem at_least (n k : Mesh Z hw) (fd : Finite_d pairs w D) (fx : Finite_d pairs w X) :
    AtLeast_d pairs n.val k.val D X ↔ k * size Z hw fd ≤ n * size Z hw fx := by
  have read {a : Mesh Z hw} {A B} (fa : Finite_d pairs w A)
      (p : prod B a.val A) (fb : Finite_d pairs w B) :
      size Z hw fb = a * size Z hw fa :=
    (mul_eq ⟨_,A,B,a.self,size_spec fa,p,size_spec fb⟩).symm
  have comp {C E} (pd : prod C k.val D) (px : prod E n.val X) :
      card C E ↔ k * size Z hw fd ≤ n * size Z hw fx := by
    have fc := ZF.finite_product_l pairs zf hw k.small fd pd
    have fe := ZF.finite_product_l pairs zf hw n.small fx px
    rw [← size_le (Z := Z) (hw := hw) fc fe,read (a := k) fd pd fc,read (a := n) fx px fe]
  constructor
  · rintro ⟨C,E,pd,px,h⟩
    exact (comp pd px).mp h
  let K := k.val
  let N := n.val
  obtainₛ C,pd := ⟪K × D⟫ using pairs
  obtainₛ E,px := ⟪N × X⟫ using pairs
  exact fun h => ⟨C,E,pd,px,(comp pd px).mpr h⟩

theorem bound_index (n k : Mesh Z hw) :
    (M.mem k.val n.val ∨ k.val = n.val) ↔ k ≤ n :=
  ⟨fun h => (le_iff_mem_eq k n).mpr (h.imp_right ext),
    fun h => ((le_iff_mem_eq k n).mp h).imp_right (congrArg Mesh.val)⟩

theorem within_iff (n k : Mesh Z hw) (fd : Finite_d pairs w D) (fx : Finite_d pairs w X)
    (sub : M.MemberSubset X D) :
    Band_d pairs n.val k.val D X ↔ k ≤ n ∧ k * size Z hw fd ≤ n * size Z hw fx ∧
      n * size Z hw fx ≤ (k + 1) * size Z hw fd := by
  constructor
  · rintro ⟨kn,lower,upper⟩
    refine ⟨(bound_index n k).mp kn,(at_least n k fd fx).mp lower,?_⟩
    rcases ((bound_index n k).mp kn).eq_or_lt with eq|lt
    · have xd := (size_le (Z := Z) (hw := hw) fx fd).mpr (inc Z sub)
      exact mul_le_mul (le_trans (le_of_eq eq.symm) (grows k one_pos).le) xd (nonneg _) (nonneg _)
    exact (at_least (k+1) n fx fd).mp
      (upper _ ((bound_index n (k+1)).mpr (step.mp lt)) (succ k).predecessor_mem)
  rintro ⟨kn,lower,upper⟩
  refine ⟨(bound_index n k).mpr kn,(at_least n k fd fx).mpr lower,?_⟩
  intro l hl kl
  have lw : M.mem l w := hl.elim ((hw.isOrdinal kp).transitive _ n.mem l) (fun h => h.symm ▸ n.mem)
  let b : Mesh Z hw := ⟨l,lw⟩
  exact (at_least b n fx fd).mpr (le_trans upper
    (mul_le_mul_of_nonneg_right (step.mp ((lt_iff k b).mpr kl)) (nonneg _)))

theorem cross {n k m l : Mesh Z hw} (fd : Finite_d pairs w D) (inh : ∃ j, M.mem j D)
    (sub : M.MemberSubset X D) (a : Band_d pairs n.val k.val D X)
    (b : Band_d pairs m.val l.val D X) : k*m ≤ (l+1)*n := by
  have fx := ZF.finite_subset_l pairs zf fd sub
  have low := ((within_iff n k fd fx sub).mp a).2.1
  have high := ((within_iff m l fd fx sub).mp b).2.2
  apply le_of_mul_le_mul_right _ ((size_pos (Z := Z) (hw := hw) fd).mpr inh)
  calc
    _ = k * size Z hw fd * m := mul_right_comm _ _ _
    _ ≤ n * size Z hw fx * m := mul_le_mul_of_nonneg_right low m.nonneg
    _ = m * size Z hw fx * n := by ac_rfl
    _ ≤ (l+1) * size Z hw fd * n := mul_le_mul_of_nonneg_right high n.nonneg
    _ = _ := mul_right_comm _ _ _

end Mesh
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
