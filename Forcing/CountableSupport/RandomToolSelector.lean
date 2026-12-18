import RandomToolName

/-! Preselecting all factor data by stage in the ground before forming any elementary hull. -/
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
variable {π : M.Domain}

variable (hE : Extensional M) (ψ : BinarySchema (0+4)) (ζ : UnarySchema 4) in
set_predicate AtStep_d / atStep_m (ρ:assign[0] w b F G E J β h) in M using hE, ψ, ζ :=
  ⟪∃ α B R D V A T t Q π, Formula.satisfies_isSuccessor_iff(β,α) ∧
    entry_sat_l(α,B,F) ∧ entry_sat_l(α,R,G) ∧ entry_sat_l(β,D,F) ∧ entry_sat_l(β,V,G) ∧
    binary_pred_sat_l(consₛ(A,consₛ(b,consₛ(R,consₛ(B,ρ)))),T,t) ∧
    RandomCode.stock_sat_l(w,D,V,Q) ∧ Issued_d(ρ,w,b,α,B,R,t,D,V,A,T,E,J,Q,π,h)⟫

def Supply (ψ : BinarySchema 4) (ρ : Env M 0) (w b F G E J β h : M.Domain) : Prop :=
  ∃ α B R D V A T t Q π, M.SuccessorOf β α ∧ ent α B F ∧ ent α R G ∧ ent β D F ∧ ent β V G ∧
    names ψ ρ B R b A T t ∧ Stock_d M w D V Q ∧
    Issued_d (M := M) kit ρ w b α B R t D V A T E J Q π h

theoremₛ tool_selector (ψ : BinarySchema 4) (ρ : Env M 0) (w b δ F G E J : M.Domain) :
    ∃ f, M.IsSetFunction pairs f ∧ ∀ β, M.mem β δ → (∃ h, Supply ψ ρ w b F G E J β h) →
      ∃ h, ent β h f ∧ Supply ψ ρ w b F G E J β h := by
  let η := (((((ρ.push w).push b).push F).push G).push E).push J
  let φ : BinarySchema 6 := {
    code := closedₛ[atStep_m_freeClosed ψ kit _ _ _ _ _ _ _ _ _
      (fun a => Fin.elim0 a) rfl rfl rfl rfl rfl rfl rfl rfl]
      atStep_m ψ kit Fin.elim0
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law β h : φ.denote η β h ↔
      AtStep_d (M := M) ψ kit ρ w b F G E J β h := by
    simp only [φ,schema_eval]
    let ξ := ((η).push β).push h
    refine (atStep_sat_l Z.1 ψ kit ξ Fin.elim0
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).trans ?_
    have eq : (⟨fun j => (Fin.elim0 j : Definitional.Term 8).eval ξ, ξ.free⟩ : Env M 0) =
        ρ := by
      rw [Env.mk.injEq]
      exact ⟨funext (fun j => Fin.elim0 j),rfl⟩
    rw [eq]
    exact Iff.rfl
  apply select_partial Z φ η _ _ δ
  intro β h
  rw [law]
  refine exists_congr fun α => exists_congr fun B => exists_congr fun R =>
    exists_congr fun D => exists_congr fun V => exists_congr fun A => exists_congr fun T =>
    exists_congr fun t => exists_congr fun Q => exists_congr fun π => ?_
  unfold names
  rw [← row_rule_env_cons_l ρ B R b A]

/-- The selected name depends on the stage, not on a particular
input list, point, master condition or generic filter. -/
theoremₛ supply {φ : UnarySchema 2} {ρ : Env M 0}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (spec : Definable.Ordered.{u} φ) (factor : Factor.{u} φ)
    (hull : Hsub_d pairs w χ I N) (sys : Row_system_d pairs δ F G b)
    (alpha : Alphabet_d pairs w E) (part : Partition_d pairs w J)
    (fn : M.IsSetFunction pairs f) (nf : M.mem f N)
    (pick : ∀ β, M.mem β δ → (∃ h, Supply (Definable.nameSchema φ) ρ w b F G E J β h) →
      ∃ h, ent β h f ∧ Supply (Definable.nameSchema φ) ρ w b F G E J β h)
    (bn : M.mem β N) (succ : M.SuccessorOf β α)
    (hb : ent α B F) (hr : ent α R G) (hd : ent β D F) (hv : ent β V G)
    (two : Two_step_d M B R B b A T L C S) (repr : Row_repr_d M α t C S D V)
    (link : Row_link_d pairs α B R D V)
    (raw : names (Definable.nameSchema φ) ρ B R b A T t) (bank : Stock_d M w D V Q) :
    ∃ π h, M.mem h N ∧ Issued_d (M := M) kit ρ w b α B R t D V A T E J Q π h := by
  have row := sys.stages α B R hb hr
  have bd := (sys.conditions.2.2 β).mpr ⟨D,hd⟩
  obtain_dep ⟨π,h,issued⟩ := issue Z enum onto hull.1 alpha part row two repr link
    (sys.stages β D V hd hv).order factor raw bank ρ
  obtain_dep ⟨u,bu,a,B',R',D',V',A',T',t',Q',p,succ',hb',hr',hd',hv',raw',bank',given⟩ :=
    pick β bd ⟨h,α,B,R,D,V,A,T,t,Q,π,succ,hb,hr,hd,hv,raw,bank,issued⟩
  have eq := Structure.SuccessorOf.predecessor_eq Z.1
    (sys.conditions.1.mem ((sys.conditions.2.2 α).mpr ⟨B,hb⟩)) succ succ'
  subst a
  have br := sys.conditions.2.1.2 α B' B hb' hb
  have rr := sys.relations.2.1.2 α R' R hr' hr
  have dr := sys.conditions.2.1.2 β D' D hd' hd
  have vr := sys.relations.2.1.2 β V' V hv' hv
  subst B' R' D' V'
  obtain_dep ⟨A₀,T₀,t₀,_,_,_,_,_,_,unique⟩ := Definable.ordered_factor Z _ spec ρ α B R b row
  obtain ⟨rfl,rfl,rfl⟩ := unique A T t raw
  obtain ⟨rfl,rfl,rfl⟩ := unique A' T' t' raw'
  have qq := Z.1.eq_of_same_members Q' Q (fun x => (bank' x).trans (bank x).symm)
  subst Q'
  exact ⟨p,u,hull_lookup Z hull fn nf bn bu,given⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
