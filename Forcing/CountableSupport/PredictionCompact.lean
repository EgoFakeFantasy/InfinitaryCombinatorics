import PredictionMatch
import PredictionDense

/-! A finite set of choices is itself the finite obstruction to compactness. -/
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
open InternalRelation
include Z in
theoremₛ match_alphabet (h : ∀ n, M.mem n w → ∃ b, Choices_d M w A n b) :
    Alphabet_d M w A := by
  intro d hd n hn
  obtain_dep ⟨b,sub,⟨x,hx,_⟩,read⟩ := h n hn
  constructor
  · obtain_dep ⟨y,ex⟩ := except_one Z w x
    exact ⟨y,(read d hd y).mpr ⟨x,hx,ex⟩⟩
  intro y my
  obtain_dep ⟨z,hz,ex⟩ := (read d hd y).mp my
  exact ⟨z,sub z hz,fun e => ((ex z).mp e).2 rfl⟩

theoremₛ compact_matches (fn : func a w w) (bound : MatchBelow_d M w A a) :
    Compact_d pairs w A := by
  intro d hd n hn X sub each
  obtain_dep ⟨b,hb,nb⟩ := fn.2.2 n hn
  have read := (bound n hn b nb).2.2 d hd
  by_cases all : M.MemberSubset b X
  · obtain_dep ⟨y,my,by'⟩ := each b all ⟨b,hb,reflexive_size Z b⟩
    obtain_dep ⟨x,hx,ex⟩ := (read y).mp my
    exact (((ex x).mp (by' x hx)).2 rfl).elim
  apply Classical.byContradiction
  intro no
  apply all
  intro x hx
  apply Classical.byContradiction
  intro miss
  obtain_dep ⟨y,ex⟩ := except_one Z w x
  exact no ⟨y,(read y).mpr ⟨x,hx,ex⟩,
    fun t ht => (ex t).mpr ⟨sub t ht,fun e => miss (e ▸ ht)⟩⟩

theoremₛ tail_matches (hw : M.IsOmega w) (target : Target_d pairs w κ)
    (sweep : Sweeps_d M w κ A f) (fg : func g w w)
    (bound : ∀ n x, ent n x g → ∃ b, Choices_d M w A n b ∧ M.mem x b) :
    ∃ a, M.mem a κ ∧ ∀ i, M.mem i κ → M.mem a i →
      ∀ v, ent i v f → Stem.Matches_d M w v g := by
  obtainₛ U,pow := ⟪𝒫(w)⟫
  obtainₛ h,fn,law := ⟪n ∈ w ↦ y ∈ U | ∃ x, entry_sat_l(n,x,g) ∧ Except_d(w,x,y)⟫ using pairs
  case total =>
    intro n hn
    obtain_dep ⟨x,_,nx⟩ := fg.2.2 n hn
    obtain_dep ⟨y,ex⟩ := except_one Z w x
    exact ⟨y,x,nx,ex⟩
  case unique =>
    rintro n _ y z ⟨x,nx,l⟩ ⟨u,nu,r⟩
    have eq := fg.1.2 n x u nx nu
    subst u
    exact Z.1.eq_of_same_members y z fun t => (l t).trans (r t).symm
  case bound =>
    rintro n y _ ⟨_,_,ex⟩
    exact (pow y).mpr fun t ht => ((ex t).mp ht).1
  obtain_dep ⟨d,_,hd⟩ := hw.1.1
  obtain_dep ⟨a,ha,ok⟩ := tail Z target sweep (g := h) hd (by
    intro k _ n hn _
    obtain_dep ⟨y,_,ny⟩ := fn.2.2 n hn
    obtain_dep ⟨_,x,nx,ex⟩ := (law n y).mp ny
    obtain_dep ⟨b,c,hx⟩ := bound n x nx
    exact ⟨y,(c.2.2 d hd y).mpr ⟨x,hx,ex⟩,ny⟩)
  refine ⟨a,ha,fun i hi ai v iv k hk => ?_⟩
  obtain_dep ⟨n,hn,kn,x,hx,nx,y,ny,out⟩ := ok i hi ai v iv k hk
  obtain_dep ⟨_,u,nu,ex⟩ := (law n y).mp ny
  have eq : x = u := Classical.byContradiction fun ne => out ((ex x).mpr ⟨hx,ne⟩)
  subst u
  exact ⟨n,hn,kn,x,hx,nx,nu⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
