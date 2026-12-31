import RandomStrict
import RandomComposition

/-! The internal ordinal induction reducing all intervals to adjacent steps and countable fusion. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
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
def Stage (w b F T N E J x γ : M.Domain) : Prop :=
  M.mem γ N → ∀ α B R D V, M.mem α N → M.mem α γ →
    ent α B F → ent α R T → ent γ D F → ent γ V T →
    Interval Z w b α B R D V N E J x

def Adjacent (w b F T N E J x γ : M.Domain) : Prop :=
  ∀ α B R β C S, M.mem α N → M.mem β N → M.MemberSubset β γ → M.SuccessorOf β α →
    ent α B F → ent α R T → ent β C F → ent β S T →
      Interval Z w b α B R C S N E J x

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    (φ : Formula 1 5) (ψ : UnarySchema 4) (ζ : UnarySchema 2) in
set_predicate Stage_d / stage_m (ρ:assign[0] w b F T N E J x γ) in M using I, hE, φ, ψ, ζ :=
  ⟪γ ∈ N → ∀ α B R D V, α ∈ N → α ∈ γ → entry_sat_l(α,B,F) → entry_sat_l(α,R,T) →
    entry_sat_l(γ,D,F) → entry_sat_l(γ,V,T) → Strict_d(ρ,w,b,α,B,R,D,V,N,E,J,x)⟫

theoremₛ stage_iff (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (alpha : Alphabet_d pairs w E)
    (sys : Row_system_d pairs δ F T b) :
    Stage_d pairs test inList win (Definable.nilEnv b) w b F T N E J x γ ↔
      Stage Z w b F T N E J x γ := by
  have link {i B R D V} (ig : M.mem i γ) (hb : ent i B F) (hr : ent i R T)
      (hd : ent γ D F) (hv : ent γ V T) :=
    sys.links i γ B R D V hb hr hd hv
      ((sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D,hd⟩)).transitive.memberSubset ig)
  constructor <;> intro step gn i B R D V ni ig hb hr hd hv
  · exact (strict_iff Z enum onto hw alpha (sys.stages i B R hb hr) (sys.stages γ D V hd hv)
      (link ig hb hr hd hv)).mp (step gn i B R D V ni ig hb hr hd hv)
  exact (strict_iff Z enum onto hw alpha (sys.stages i B R hb hr) (sys.stages γ D V hd hv)
    (link ig hb hr hd hv)).mpr (step gn i B R D V ni ig hb hr hd hv)

/-- The recursion only uses strict intervals. For a successor with
left endpoint equal to its predecessor, directly use the adjacent
theorem. The equal-endpoint version need not hold for trial lists. -/
theoremₛ stages (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs w χ I N) (sys : Row_system_d pairs δ F T b)
    (hd : ent γ D F) (prep : Parameters Z w b F T D N E J)
    (next : Adjacent Z w b F T N E J x γ)
    (limit : ∀ i C S, M.IsLimitOrdinal i → M.mem i N → M.MemberSubset i γ →
      ent i C F → ent i S T → (∀ j, M.mem j i → Stage Z w b F T N E J x j) →
      ∀ α B R, M.mem α N → M.mem α i → ent α B F → ent α R T →
        Interval Z w b α B R C S N E J x) :
    Stage Z w b F T N E J x γ := by
  let η := ((((((((Definable.nilEnv b).push w).push b).push F).push T).push N).push E).push J).push x
  let ψ : UnarySchema 8 := {
    code := closedₛ[stage_m_freeClosed test inList win _ _ _ _ _ _ _ _ _ _
      test_closed (fun a => Fin.elim0 a) rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      stage_m test inList win Fin.elim0
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law i : ψ.denote η i ↔ Stage Z w b F T N E J x i := by
    simp only [ψ,schema_eval]
    let ξ := η.push i
    refine (stage_sat_l pairs Z.1 test inList win ξ Fin.elim0
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).trans ?_
    have eq : (⟨fun j => (Fin.elim0 j : Definitional.Term 9).eval ξ, ξ.free⟩ : Env M 0) =
        Definable.nilEnv b := by
      rw [Env.mk.injEq]
      exact ⟨funext (fun j => Fin.elim0 j),rfl⟩
    rw [eq]
    exact stage_iff Z enum onto hull.1 prep.alpha sys
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D,hd⟩)
  apply (law γ).mp
  apply ord.inductionWithin (ψ.denote η)
  · obtain_dep ⟨C,sep⟩ := ZF.separation_exists_d zf ψ.neg η γ
    exact ⟨C, fun i => by simpa only [schema_eval,UnarySchema.neg,Formula.satisfies_neg_iff] using sep i⟩
  intro i io le ih
  have ig : M.MemberSubset i γ := le.elim (fun eq => eq ▸ fun _ h => h) ord.transitive.memberSubset
  apply (law i).mpr
  intro ni α B R C S an ai hb hr hc hs
  rcases io.classify Z.1 with zero | ⟨j,jo,succ⟩ | lim
  · exact (zero α ai).elim
  · obtain_dep ⟨hw,_,_,hh,_,_,_,_,_,model,inc,elem⟩ := id hull
    have jn := selem_predecessor_l pairs model.2 (ZF.h_transitive_l pairs zf hh) zf hw inc elem ni jo succ
    rcases (succ α).mp ai with aj | eq
    · have ji := succ.predecessor_mem
      obtain_dep ⟨P,L,hp,hl⟩ := prefix_rows Z sys hc ji
      obtain_dep ⟨V,hv⟩ := (sys.relations.2.2 γ).mp ((sys.conditions.2.2 γ).mpr ⟨D,hd⟩)
      exact combine Z enum onto hull sys prep an jn ni (jo.transitive.memberSubset aj)
        (io.transitive.memberSubset ji) hb hr hp hl hc hs (sys.links i γ C S D V hc hs hd hv ig).mem
        ((law j).mp (ih j ji) jn α B R P L an aj hb hr hp hl)
        (next j P L i C S jn ni ig succ hp hl hc hs)
    have same := Z.1.eq_of_same_members α j eq
    subst α
    exact next j B R i C S jn ni ig succ hb hr hc hs
  exact limit i C S lim ni ig hc hs (fun j ji => (law j).mp (ih j ji)) α B R an ai hb hr

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
