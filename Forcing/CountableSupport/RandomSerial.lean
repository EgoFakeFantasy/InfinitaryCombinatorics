import RandomFrameStep

/-! Internal choice of a coupled sequence of masters, quotient names, and lists. -/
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
structure Run (w b F T D V N A L Q E J x W G : M.Domain) : Prop where
  funcG : ∃ X, func G w X
  state : ∀ i z, ent i z G →
    Frame_d pairs test inList lead (Definable.nilEnv b) w b F T D V N A L Q E J x i z
  edge : ∀ i j z t, M.SuccessorOf j i → ent i z G → ent j t G →
    Edge_d pairs lead carry (Definable.nilEnv b) w b F T D V N A L Q E J x W i z t

/-- Internal indexed choice also handles nonstandard stages. -/
theoremₛ serial (hw : M.IsOmega w) (zero : ∀ t, ¬M.mem t b)
    (init : Frame_d pairs test inList lead (Definable.nilEnv b) w b F T D V N A L Q E J x b a)
    (step : ∀ i j z, M.mem i w → M.SuccessorOf j i →
      Frame_d pairs test inList lead (Definable.nilEnv b) w b F T D V N A L Q E J x i z →
        ∃ t, Frame_d pairs test inList lead (Definable.nilEnv b) w b F T D V N A L Q E J x j t ∧
          Edge_d pairs lead carry (Definable.nilEnv b) w b F T D V N A L Q E J x W i z t) :
    ∃ G, ent b a G ∧ Run Z w b F T D V N A L Q E J x W G := by
  let ρ := ((((((((((((((Definable.nilEnv b).push w).push b).push F).push T).push D).push V).push N).push A).push L).push Q).push E).push J).push x).push W
  let φ : BinarySchema 14 := {
    code := closedₛ[frame_m_freeClosed test inList lead _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      test_closed (fun a => Fin.elim0 a) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      frame_m test inList lead Fin.elim0
      (.bound 15) (.bound 14) (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 1) .newest }
  have rel i z : φ.denote ρ i z ↔
      Frame_d pairs test inList lead (Definable.nilEnv b) w b F T D V N A L Q E J x i z := by
    simp only [φ,schema_eval]
    let ξ := ((ρ).push i).push z
    refine (frame_sat_l pairs Z.1 test inList lead ξ Fin.elim0
      (.bound 15) (.bound 14) (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 1) .newest).trans ?_
    have eq : (⟨fun j => (Fin.elim0 j : Definitional.Term 16).eval ξ, ξ.free⟩ : Env M 0) =
        Definable.nilEnv b := by
      rw [Env.mk.injEq]
      exact ⟨funext (fun j => Fin.elim0 j),rfl⟩
    rw [eq]
    exact Iff.rfl
  let ψ : UnarySchema 16 := {
    code := closedₛ[edge_m_freeClosed lead carry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun a => Fin.elim0 a) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      edge_m lead carry Fin.elim0
      (.bound 16) (.bound 15) (.bound 14) (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1)
      .newest }
  have move i z t : ψ.denote (((ρ).push i).push z) t ↔
      Edge_d pairs lead carry (Definable.nilEnv b) w b F T D V N A L Q E J x W i z t := by
    simp only [ψ,schema_eval]
    let ξ := (((ρ).push i).push z).push t
    refine (edge_sat_l pairs Z.1 lead carry ξ Fin.elim0
      (.bound 16) (.bound 15) (.bound 14) (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1)
      .newest).trans ?_
    have eq : (⟨fun j => (Fin.elim0 j : Definitional.Term 17).eval ξ, ξ.free⟩ : Env M 0) =
        Definable.nilEnv b := by
      rw [Env.mk.injEq]
      exact ⟨funext (fun j => Fin.elim0 j),rfl⟩
    rw [eq]
    exact Iff.rfl
  obtain_dep ⟨X,G,seq,start,st,next⟩ := ZFC.class_indexed_choice_l pairs Z φ ψ ρ hw zero
    ((rel b a).mpr init) (by
      intro i j z hi ij ok
      obtain_dep ⟨t,good,more⟩ := step i j z hi ij ((rel i z).mp ok)
      exact ⟨t,(rel j t).mpr good,(move i z t).mpr more⟩)
  exact ⟨G,start,⟨X,seq⟩,fun i z iz => (rel i z).mp (st i z iz),
    fun i j z t ij iz jt => (move i z t).mp (next i j z t ij iz jt)⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
