import MatrixRule

/-! Monotonicity under inclusion of schedules and the exact recursion formula. -/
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

/-- A live lower iterand can never disappear on passing to a
larger schedule. The forced preorder and top follow from lift. -/
theoremₛ run_along (hw : M.IsOmega w) (ps : Plan_d M S) (pu : Plan_d M U)
    (sub : M.MemberSubset S U) (low : Run pairs w b δ S F G) (high : Run pairs w b δ U H K) :
    Along_d M probe δ b F G H K := by
  intro i j _ succ B R D V E I X Y hb hr hd hv he hi hx hy incl
  rcases branch Z hw ps low succ hb hr he hi with ⟨A,T,t,pick,h,left⟩ | ⟨_,rfl,rfl⟩
  · have lo := low.1.stages i B R hb hr
    have up := high.1.stages i D V hd hv
    have p := pick_mono sub pick
    rcases branch Z hw pu high succ hd hv hx hy with ⟨P,Q,r,other,_,right⟩ | ⟨off,_⟩
    · obtain ⟨rfl,rfl,rfl⟩ := pick_unique pu p other
      exact same_step Z lo up incl h left right
    exact (off ⟨A,T,t,p,(lift Z lo up incl h).1⟩).elim
  exact .inl ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩

theoremₛ run_complete (hw : M.IsOmega w) (ps : Plan_d M S) (pu : Plan_d M U)
    (sub : M.MemberSubset S U) (low : Run pairs w b δ S F G) (high : Run pairs w b δ U H K)
    (hi : M.mem i δ) : Column_d M F G H K i :=
  columns Z hw ⟨low.1,low.2.1⟩ ⟨high.1,high.2.1⟩ (run_along Z hw ps pu sub low high) hi

noncomputable def runSchema : BinarySchema 4 := row_iteration_s advance false

variable (hE : Extensional M) (ψ : BinarySchema 4) in
set_predicate RunRead_d / runRead_m (w b δ S F G) in M using hE, ψ :=
  ⟪binary_pred_anchor_l(rowₛ[δ,b,w,S],F,G,S)⟫

theoremₛ run_read (I : kpair_convention_l.Interpretation M) (hE : Extensional M) :
    RunRead_d (M := M) runSchema w b δ S F G ↔ Run I w b δ S F G := by
  have eq : (⟨Surface.sp_cons δ (Surface.sp_cons b (Surface.sp_cons w
      (Surface.sp_cons S Fin.elim0))),fun _ => S⟩ : Env M 4) =
      (row_op_env_l (planEnv S) w b).push δ := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (fun j => Fin.elim0 j))))),rfl⟩
  unfold RunRead_d
  rw [eq]
  exact row_iteration_denote_l I hE advance (planEnv S) false w b δ F G

noncomputable def run_m {n} (w b δ S F G : Term n) := runRead_m runSchema w b δ S F G

@[simp] theoremₛ run_m_freeClosed {n} (w b δ S F G : Term n)
    (hw : w.freeSupport = []) (hb : b.freeSupport = []) (hd : δ.freeSupport = [])
    (hs : S.freeSupport = []) (hf : F.freeSupport = []) (hg : G.freeSupport = []) :
    (run_m w b δ S F G).FreeClosed := runRead_m_freeClosed runSchema _ _ _ _ _ _ hw hb hd hs hf hg

theoremₛ run_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {n} (ρ : Env M n) (w b δ S F G : Term n) :
    Formula.satisfies ρ (run_m w b δ S F G) ↔
      Run I (w.eval ρ) (b.eval ρ) (δ.eval ρ) (S.eval ρ) (F.eval ρ) (G.eval ρ) :=
  (runRead_sat_l runSchema ρ w b δ S F G).trans (run_read I hE)

end Matrix
end InfinitaryCombinatorics.CountableSupport
