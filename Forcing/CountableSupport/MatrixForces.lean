import MatrixWitness

/-! The terminal forcing calculation and the concrete Cohen matrix it uses. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
local_alias "fin" => Finite_d pairs
local_alias "prod" => M.IsCartesianProduct pairs
noncomputable def witnessBody : Formula 1 2 := witness_m .newest (.bound 1)
theorem witnessClosed : witnessBody.FreeClosed := witness_m_freeClosed _ _ rfl rfl

variable (M : Structure.{u}) in
attribute [local simp] witnessClosed in
set_predicate WitnessCheck_d / witnessCheck_m (B R b A T) in M
    using (2 : Nat), witnessBody, witnessClosed satisfies witnessCheck_read_l :=
  ⟪force_at_anchor_sat_l(rowₛ[A,T],B,R,B,b,T)⟫

theoremₛ witnessCheck_sat_l (M : Structure.{u}) (hE : Extensional M) {n}
    (ρ : Env M n) (B R b A T : Term n) :
    Formula.satisfies ρ (witnessCheck_m B R b A T) ↔
      Forces_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) witnessBody
        (ord_env_l M (A.eval ρ) (T.eval ρ)) (b.eval ρ) := by
  simp only [witnessCheck_read_l M hE,WitnessCheck_d]
  apply forces_env_l hE witnessBody witnessClosed
  exact Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))

/-- A reusable truth-lemma test with two checked parameters. -/
theoremₛ force_checked (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M i D V b) (φ : Formula 1 2) (closed : φ.FreeClosed)
    (cw : Check_d M b x c) (cg : Check_d M b y d)
    (read : ∀ H, Generic_d M D V D H → H b →
      let N := extension_l M zf D V D H
      ∀ e : M.Domain → N.Domain,
        (∀ a t, Check_d M b a t → Qval_d M D V D H t (e a)) →
        (∀ a z, z ∈ e a ↔ ∃ p, M.mem p a ∧ e p = z) → Function.Injective e →
        Formula.satisfies (ord_env_l N (e x) (e y)) φ) :
    Forces_d M D V D φ (ord_env_l M c d) b := by
  have nc := check_name_l M (check_range_l M zf) row.base cw
  have nd := check_name_l M (check_range_l M zf) row.base cg
  have ok : ∀ v : Term 2, Name_d M D (v.eval (ord_env_l M c d)) := by
    intro v
    cases v with
    | free _ => exact nd
    | bound j => exact Fin.cases nc (fun _ => nd) j
  apply test_regular Z enum onto row.order (forces_regular_l row.order zf φ _ ok) row.base
  intro H gen gb
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l row.order zf gen gb
  let N := extension_l M zf D V D H
  exact (forcing_closed_truth_l zf row.order gen φ closed (ord_env_l M c d)
    (ord_env_l N (e x) (e y)) (Fin.cases (chk _ _ cw) (Fin.cases (chk _ _ cg)
      (fun j => Fin.elim0 j)))).mpr (read H gen gb e chk full inj)

theoremₛ forces_witness (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (box : Box pairs w b δ γ W X L F G D V P Q A T t) (og : ord γ)
    (book : Free_d M w P Q E) (cw : Check_d M b w c) (cg : Check_d M b γ d) :
    Forces_d M D V D witnessBody (ord_env_l M c d) b := by
  have row := Box.row Z box
  apply force_checked Z enum onto row witnessBody witnessClosed cw cg
  intro H gen _ N e chk full inj
  have C₀ := preserves_zfc_l row.order Z gen
  let I := kpair_interpretation_l N C₀.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C₀)))
  exact (witness_sat_l I C₀.1 (ord_env_l N (e w) (e γ)) .newest (.bound 1)).mpr
    (witness Z box gen e chk full inj C₀ og book)

theoremₛ cohen_box (γ : M.Domain) (og : ord γ) :
    ∃ w P Q r b δ A T t W X L F G D V, Cohen_spec_d pairs w P Q ∧ Top_d (M := M) P Q r ∧
      M.SuccessorOf δ γ ∧ Check_d M b r t ∧ Box pairs w b δ γ W X L F G D V P Q A T t ∧
      SupportsMaps_d pairs w b W L ∧ Axes_d M b W L := by
  have sat := FirstOrderSemantics.sound_l Z derives_cohen_matrix
  rw [Structure.satisfiesSentence_iff] at sat
  rcases (cohenMatrix_sat_l pairs Z.1 (Definable.nilEnv γ)).mp (sat (fun _ => γ)) γ og with
    ⟨w,P,Q,r,hw,spec,top,b,δ,A,T,t,W,X,L,_,s,ca,ct,cy,c,pow,grid,exec,supp,axes⟩
  obtain_dep ⟨F,G,cell⟩ := (grid.2.1 W ((pow W).mpr (fun _ h => h))).2
  have sys := ((grid.2.2.1 W F G).mp cell).2.1
  obtain_dep ⟨D,hd⟩ := (sys.conditions.2.2 γ).mp s.predecessor_mem
  obtain_dep ⟨V,hv⟩ := (sys.relations.2.2 γ).mp s.predecessor_mem
  have pre := (cohen_spec_top_l pairs zf spec).1
  -- Q is already restricted to P × P, so P itself is a valid zero marker.
  have oq : order P Q P := by
    refine ⟨pre.1,pre.2,?_⟩
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,rel⟩ := spec
    exact fun p _ edge => (KP.mem_irrefl_d kp P ((rel p P).mp edge).2.1).elim
  exact ⟨w,P,Q,r,b,δ,A,T,t,W,X,L,F,G,D,V,spec,top,s,cy,
    ⟨hw,pow,grid,exec,cell,hd,hv,oq,ca,ct,c⟩,supp,axes⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
