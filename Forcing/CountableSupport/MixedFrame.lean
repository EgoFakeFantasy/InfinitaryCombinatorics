import MixedHistory
import PreliminaryLevels

/-! Keep the ground orders, guardrails, schedule and actual rows together for simultaneous estimates. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Preliminary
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
variable {π ℓ ν₀ ν₁ ν₂ ν₃ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ : M.Domain}
open Bookkeeping
local_alias "key" => Matrix.Triple_d M
variable {P₀ R₀ T₀ B₀ A₀ Q₀ F₀ V₀ D₀ G₀ S₀ W₀ U₀ J₀ K₀ X₀ Y₀ L₀ H₀ N₀ E₀ : M.Domain}
structure Sizes (I₀ : kpair_convention_l.Interpretation M) (w α μ ν θ ρ ℓ : M.Domain) : Prop where
  hw : M.IsOmega w
  nxt : M.IsHartogsNumber I₀ α μ
  cap : Capacity_d I₀ ν μ
  target : Target_d I₀ w μ
  im : M.IsInfiniteCardinal I₀ w μ
  iv : M.IsInfiniteCardinal I₀ w ν
  it : M.IsInfiniteCardinal I₀ w θ
  ir : M.IsInfiniteCardinal I₀ w ρ
  il : M.IsInfiniteCardinal I₀ w ℓ
  vm : M.mem ν μ
  tv : M.mem θ ν
  rt : M.mem ρ θ
  lr : M.mem ℓ ρ

theoremₛ sizes
    (lvl : DiagramCodes.Levels_d pairs w α μ ν θ₂ θ θ₄ ρ θ₆ ℓ) :
    Sizes pairs w α μ ν θ ρ ℓ := by
  obtain ⟨hw,nxt,m,v,a,t,b,r,d,l,_,wl⟩ := lvl
  have lr := r.1.1.1.transitive θ₆ r.2.2.1 ℓ d.2.2.1
  have rt := t.1.1.1.transitive θ₄ t.2.2.1 ρ b.2.2.1
  have tv := v.1.1.1.transitive θ₂ v.2.2.1 θ a.2.2.1
  have wr := r.1.1.1.transitive ℓ lr w wl
  have wt := t.1.1.1.transitive ρ rt w wr
  have wv := v.1.1.1.transitive θ tv w wt
  exact ⟨hw,nxt,m.2.2.2,⟨m.1,m.1.1.1.transitive ν m.2.2.1 w wv⟩,
    m.2.1,v.2.1,t.2.1,r.2.1,l,m.2.2.1,tv,rt,lr⟩

/-- A single run will witness all the relational estimates. In particular
the tests for the three kinds of goodness may be chosen afterwards. -/
structure Frame (I₀ : kpair_convention_l.Interpretation M)
    (w α μ ν θ ρ ℓ c N b π δ L P o Y A H W E T Q B J g R t K Q₀ L₀ S F G : M.Domain) : Prop where
  labels : Eventual.Stock_d I₀ w μ θ P Y
  scale : Sizes I₀ w α μ ν θ ρ ℓ
  alpha : RandomCode.Alphabet_d I₀ w c
  box : M.IsCartesianProduct I₀ N w w
  rect : M.IsCartesianProduct I₀ L ν N
  len : Length_d I₀ w α μ π δ
  sp : M.CardinalLessOrEqual I₀ P μ
  sy : M.CardinalLessOrEqual I₀ Y θ
  fixed₀ : Fixed_d I₀ w b δ P Y A H W E T Q B
  plan : Book_d I₀ b α μ ν π E L J g
  cp : Check_d M b P R
  ct : Check_d M b o t
  ck : Check_d M b Q₀ K
  pre : Preord_d M P Q₀
  top : Top_d (M := M) P Q₀ o
  book : Matrix.Free_d M w P Q₀ L₀
  dense : ∃ U, Dense_set_d M P Q₀ P U ∧ M.CardinalLessOrEqual I₀ U w
  sys : Row_system_d I₀ δ F G b
  fs : Row_system_supp_d I₀ false w F
  loaded : Loaded_d M δ b S F G
  cc : AllCCC_d I₀ w F G
  along : Along_d I₀ w b t P E H T Q δ F G
  hist : History_d M w b μ ν θ ρ ℓ c A R t K J π S F G

variable (row : Frame pairs w α μ ν θ ρ ℓ c N b π δ L P o Y A H W E T Q B J g R t K Q₀ L₀ S F G)
include row

theoremₛ Frame.mix : Prediction.Mixed_d pairs w b t P R δ S F G :=
  ⟨row.scale.hw,row.cp,row.sys,row.fs,row.loaded,row.cc,
   Y,A,H,W,E,T,Q,B,row.fixed₀,row.along⟩

theoremₛ Frame.first (sub : M.MemberSubset κ α) :
    Prediction.First_d M w κ b t P R S L₀ Q₀ :=
  ⟨row.pre,row.book,⟨o,row.top,row.ct⟩,K,row.ck,fun i hi =>
    history_free Z row.sys row.len.2.2.1 row.hist (row.len.2.2.2.1 i (sub i hi))
      (row.plan.2.1 i (sub i hi))⟩

theoremₛ Frame.last : ∃ D V, ent π D F ∧ ent π V G := by
  have hp := row.len.2.2.1.predecessor_mem
  obtain_dep ⟨D,hd⟩ := (row.sys.conditions.2.2 π).mp hp
  obtain_dep ⟨V,hv⟩ := (row.sys.relations.2.2 π).mp hp
  exact ⟨D,V,hd,hv⟩

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
