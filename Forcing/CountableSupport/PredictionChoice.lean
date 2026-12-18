import PredictionActive

/-! Turn a ground resistance argument into a single uniform cutoff for an arbitrary name, without assuming global totality. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Prediction
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Escape
local_alias "says" => Escape.Says_d M
section
variable (M : Structure.{u})
set_predicate Decides_d / decides_m (D V b s n y p) in M :=
  ⟪∃ z, kpair_sat_l(z,n,y) ∧ named_mem_sat_l(D,V,D,b,s,z,p)⟫

/-- Totalize a partial name only below conditions under which
the indicated entry can never have a legal value. -/
set_predicate Guess_d / guess_m (D V b A d s n y p) in M :=
  ⟪Bounding.mark_sat_l(A,d,n,y) ∧ (Decides_d(D,V,b,s,n,y,p) ∨
    ¬ ∃ q ∈ D, entry_sat_l(q,p,V) ∧ ∃ u, Bounding.mark_sat_l(A,d,n,u) ∧ Decides_d(D,V,b,s,n,u,q))⟫

set_predicate Hit_d / hit_m (w b t P L D V A d s k i q) in M :=
  ⟪∃ n ∈ w, k ∈ n ∧ ∃ x ∈ w, Says_d(b,t,P,L,D,V,i,n,x,q) ∧
    ∃ y, Guess_d(D,V,b,A,d,s,n,y,q) ∧ x ∉ y⟫

set_predicate Fails_d / fails_m (w b t P L D V A d s k i p) in M :=
  ⟪∀ q ∈ D, entry_sat_l(q,p,V) → ¬ Hit_d(w,b,t,P,L,D,V,A,d,s,k,i,q)⟫
end

include Z in
theoremₛ lower (O : order D V D) (hp : M.mem p D) (hq : M.mem q D) (qp : ent q p V)
    (guess : Guess_d M D V b A d s n y p) : Guess_d M D V b A d s n y q := by
  refine ⟨guess.1,?_⟩
  rcases guess.2 with ⟨z,tag,m⟩ | no
  · exact Or.inl ⟨z,tag,named_mem_lower_l O p q hp ⟨hq,nz Z hq,qp⟩ m⟩
  exact Or.inr fun ⟨r,hr,rq,yes⟩ => no ⟨r,hr,O.trans _ _ _ hr hq hp rq qp,yes⟩

theoremₛ choose (O : order D V D) (legal : Alphabet_d M w A) (hd : M.mem d w)
    (s b : M.Domain) (hn : M.mem n w) (hp : M.mem p D) :
    ∃ q, M.mem q D ∧ ent q p V ∧ ∃ y, Guess_d M D V b A d s n y q := by
  by_cases has : ∃ q, M.mem q D ∧ ent q p V ∧ ∃ y, mark A d n y ∧ Decides_d M D V b s n y q
  · obtain_dep ⟨q,hq,qp,y,my,yes⟩ := has
    exact ⟨q,hq,qp,y,my,Or.inl yes⟩
  obtain_dep ⟨y,my⟩ := (legal d hd n hn).1
  exact ⟨p,hp,O.refl p hp,y,my,Or.inr has⟩

include Z in
theoremₛ uniform (O : order D V D) (legal : Alphabet_d M w A)
    (res : Resists_d M w κ b t P L D V A) (hd : M.mem d w) (hk : M.mem k w) (s : M.Domain) :
    ∃ a, M.mem a κ ∧ ∀ i, M.mem i κ → M.mem a i → ∀ p, M.mem p D →
      ∃ q, M.mem q D ∧ ent q p V ∧ Hit_d M w b t P L D V A d s k i q := by
  obtainₛ W,un := ⟪κ ∪ D⟫
  obtainₛ f,_r,edge := ⟪i, p ∈ W | Fails_d(w,b,t,P,L,D,V,A,d,s,k,i,p)⟫ using pairs
  apply Classical.byContradiction
  intro no
  apply res d hd k hk f
  · intro a ha
    apply Classical.byContradiction
    intro none
    refine no ⟨a,ha,fun i hi ai p hp => ?_⟩
    apply Classical.byContradiction
    intro miss
    exact none ⟨i,hi,ai,p,hp,(edge i p).mpr
      ⟨(un i).mpr (.inl hi),(un p).mpr (.inr hp),fun q hq qp hit => miss ⟨q,hq,qp,hit⟩⟩⟩
  intro n hn kn p hp
  obtain_dep ⟨q,hq,qp,y,g⟩ := choose O legal hd s b hn hp
  refine ⟨q,hq,qp,y,g.1,fun i hi u hu iu r hr rq ru x hx say => ?_⟩
  apply Classical.byContradiction
  intro out
  exact ((edge i u).mp iu).2.2 r hr ru ⟨n,hn,kn,x,hx,say,y,lower Z O hq hr rq g,out⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
