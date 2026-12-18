import RandomPassage

/-! Backward induction for trial lists along arbitrary internal finite intervals. -/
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
variable (hE : Extensional M) (φ : UnarySchema 2) in
set_predicate Backward_d / backward_m (ρ:assign[0] w b D V Q E J x d q z t) in M using hE, φ :=
  ⟪(∃ a ε, kpair_sat_l(t,a,ε) ∧ Success_d(ρ,w,b,D,V,Q,E,J,x,d,q,ε)) →
    ∃ y θ, kpair_sat_l(z,y,θ) ∧ Success_d(ρ,w,b,D,V,Q,E,J,x,d,q,θ)⟫

namespace Aligned
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (a₀ : Aligned Z w b δ F T γ D V N A L Q E J x W G H q)
include onto a₀

/-- Transitive propagation rather than external induction on the gap
between the two internal indices. -/
theoremₛ propagate (hd : M.mem d w) (ij : M.mem i j) (iz : ent i z G) (jt : ent j t G)
    (key : KPair_d M z y θ) (new : KPair_d M t a ε)
    (good : Succeeds Z w b D V Q E J x d q ε) : Succeeds Z w b D V Q E J x d q θ := by
  let ρ := ((((((((((Definable.nilEnv b).push w).push b).push D).push V).push Q).push E).push J).push x).push d).push q
  let φ : BinarySchema 10 := {
    code := closedₛ[backward_m_freeClosed win _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun a => Fin.elim0 a) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      backward_m win Fin.elim0
      (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have law z t : φ.denote ρ z t ↔
      Backward_d (M := M) win (Definable.nilEnv b) w b D V Q E J x d q z t := by
    simp only [φ,schema_eval]
    let ξ := ((ρ).push z).push t
    refine (backward_sat_l Z.1 win ξ Fin.elim0
      (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest).trans ?_
    have eq : (⟨fun j => (Fin.elim0 j : Definitional.Term 12).eval ξ, ξ.free⟩ : Env M 0) =
        Definable.nilEnv b := by
      rw [Env.mk.injEq]
      exact ⟨funext (fun j => Fin.elim0 j),rfl⟩
    rw [eq]
    exact Iff.rfl
  obtain_dep ⟨_,seq⟩ := a₀.run.funcG
  have fin := a₀.sys.stages γ D V a₀.hd a₀.hv
  have kw := (a₀.hw.isOrdinal kp).transitive.memberSubset hd
  have see {i z y θ} (iz : ent i z G) (key : KPair_d M z y θ) :=
    success_iff (Q := Q) (J := J) (x := x) Z enum onto a₀.hw a₀.alpha kw fin a₀.hq (terminal_name Z a₀ iz key) (Definable.nilEnv b)
  have chain := ZF.rel_chain_l pairs zf φ ρ a₀.hw seq (by
    intro u v r _ _ _ uv vr
    exact (law u r).mpr fun g => (law u v).mp uv ((law v r).mp vr g)) (by
    intro i j z t ij iz jt
    apply (law z t).mpr
    rintro ⟨a,ε,ta,out⟩
    obtain_dep ⟨y,θ,_,_,_,_,_,_,_,key,_⟩ := a₀.run.state i z iz
    exact ⟨y,θ,key,(see iz key).mpr
      ((passage Z enum onto a₀ ij iz jt key ta).1 d ((see jt ta).mp out))⟩)
  obtain_dep ⟨y',θ',key',ok⟩ := (law z t).mp (chain i j z t ij iz jt)
    ⟨a,ε,new,(see jt new).mpr good⟩
  have same := (kpair_injective_l M key' key).2
  subst θ'
  exact (see iz key).mp ok

/-- All finite cutoffs at every row, with no standardness assumption
on the model's naturals. -/
theoremₛ every_cutoff (iz : ent i z G) (key : KPair_d M z y θ) (d : M.Domain) (hd : M.mem d w) :
    Succeeds Z w b D V Q E J x d q θ := by
  obtain_dep ⟨_,seq⟩ := a₀.run.funcG
  have hi := seq.input_mem_of_pairMember iz
  have hw := a₀.hw
  have ord := hw.isOrdinal kp
  have larger : ∃ j, M.mem j w ∧ M.mem i j ∧ M.mem d j := by
    obtain_dep ⟨k,ik,hk⟩ := hw.1.2 i hi
    rcases ord.wellOrder.linear.compare i hi d hd with eq | lt | gt
    · exact ⟨k,hk,ik.predecessor_mem,(Z.1.eq_of_same_members i d eq) ▸ ik.predecessor_mem⟩
    · obtain_dep ⟨j,dj,hj⟩ := hw.1.2 d hd
      exact ⟨j,hj,(dj i).mpr (.inl lt),dj.predecessor_mem⟩
    exact ⟨k,hk,ik.predecessor_mem,(ik d).mpr (.inl gt)⟩
  obtain_dep ⟨j,hj,ij,dj⟩ := larger
  obtain_dep ⟨t,_,jt⟩ := seq.2.2 j hj
  obtain_dep ⟨a,ε,_,_,_,_,_,_,_,new,_⟩ := a₀.run.state j t jt
  exact propagate Z enum onto a₀ hd ij iz jt key new
    (late Z enum onto a₀ jt new ij ((ord.mem hj).transitive.memberSubset dj))
end Aligned

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
