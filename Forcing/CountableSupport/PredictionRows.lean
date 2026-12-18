import PredictionNull

/-! Slalom tests use the same finite-size criterion as the internal measure algebra. -/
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
open DiagramCodes InternalRelation
section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate Fits_d / fitsSize_m (w d m y) in M using I₀ :=
  ⟪y ⊆ w ∧ ∃ W, Formula.satisfies_isCartesianProduct_iff(W,d,m) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(y,W)⟫

/-- All finite multiples of one slalom width. Passing to a larger
multiple is allowed once for the whole response sequence. -/
set_predicate Widths_d / widths_m (w h A) in M using I₀ :=
  ⟪∀ n ∈ w, ∀ m, entry_sat_l(n,m,h) → ∀ d ∈ w, ∀ y,
    Bounding.mark_sat_l(A,d,n,y) ↔ Fits_d(w,d,m,y)⟫
end

theoremₛ widths (fh : func h w w) : ∃ A, Widths_d pairs w h A := by
  obtainₛ N,prod' := ⟪w × w⟫ using pairs
  obtainₛ Y,pow := ⟪𝒫(w)⟫
  obtainₛ U,un := ⟪N ∪ Y⟫
  obtainₛ A,_r,table := ⟪v, y ∈ U | ∃ d n m, kpair_sat_l(v,d,n) ∧
    entry_sat_l(n,m,h) ∧ Fits_d(w,d,m,y)⟫ using pairs
  refine ⟨A,fun n hn m nm d hd y => ?_⟩
  constructor
  · rintro ⟨v,p,e⟩
    obtain_dep ⟨_,_,j,i,c,q,ic,rest⟩ := (table v y).mp e
    obtain ⟨rfl,rfl⟩ := pairs.injective p q
    have eq := fh.1.2 n c m ic nm
    subst c
    exact rest
  intro fits
  obtain_dep ⟨v,p⟩ := pairs.total d n
  exact ⟨v,p,(table v y).mpr ⟨(un v).mpr (.inl ((prod' v).mpr ⟨d,hd,n,hn,p⟩)),
    (un y).mpr (.inr ((pow y).mpr fits.1)),d,n,m,p,nm,fits⟩⟩

theoremₛ width_tests (hw : M.IsOmega w) (fh : func h w w)
    (law : Widths_d pairs w h A) : Alphabet_d M w A ∧ Compact_d pairs w A := by
  have finite d m W (hd : M.mem d w) (hm : M.mem m w) (rect : prod W d m) : fin w W :=
    ZF.finite_product_l pairs zf hw ⟨d,hd,reflexive_size Z d⟩ ⟨m,hm,reflexive_size Z m⟩ rect
  constructor
  · intro d hd n hn
    obtain_dep ⟨m,hm,nm⟩ := fh.2.2 n hn
    obtainₛ W,rect := ⟪d × m⟫ using pairs
    obtain_dep ⟨o,empty,_⟩ := hw.1.1
    obtain_dep ⟨k,hk,wk⟩ := finite d m W hd hm rect
    refine ⟨⟨o,(law n hn m nm d hd o).mpr
      ⟨fun x hx => (empty x hx).elim,W,rect,
        ZF.exists_inclusionInjection zf pairs (fun x hx => (empty x hx).elim)⟩⟩,?_⟩
    intro y my
    obtain_dep ⟨sub,T,dt,yt⟩ := (law n hn m nm d hd y).mp my
    have yt' := CantorMass.trans Z yt (CantorMass.product Z dt rect
      (reflexive_size Z d) (reflexive_size Z m))
    obtain_dep ⟨x,hx,high⟩ := ZF.finite_nat_bound_l pairs zf hw
      ⟨k,hk,CantorMass.trans Z yt' wk⟩ sub
    exact ⟨x,hx,fun e => KP.mem_irrefl_d kp x (high x e)⟩
  intro d hd n hn X sub each
  obtain_dep ⟨m,hm,nm⟩ := fh.2.2 n hn
  obtainₛ W,rect := ⟪d × m⟫ using pairs
  refine ⟨X,(law n hn m nm d hd X).mpr ⟨sub,W,rect,?_⟩,fun _ e => e⟩
  apply CantorMass.finite_test Z hw (finite d m W hd hm rect)
  intro F fx ff
  obtain_dep ⟨y,my,fy⟩ := each F fx ff
  obtain_dep ⟨_,T,dt,yt⟩ := (law n hn m nm d hd y).mp my
  exact CantorMass.trans Z (subset_size Z fy yt) (CantorMass.product Z dt rect
    (reflexive_size Z d) (reflexive_size Z m))

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
