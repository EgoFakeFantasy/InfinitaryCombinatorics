import RestrictedRandomOrder

/-! The restricted family decides every finite prefix and escapes every specified code densely. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Random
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
open Prediction
open DiagramCodes InternalRelation
open CantorMass
theoremₛ fixed_prefix (hw : M.IsOmega w) (py : M.IsPowerSetOf T w)
    (hn : M.mem n w) (xt : M.MemberSubset X T) (big : ¬ Null_d pairs w T X) :
    ∃ C Y, Clopen_d M w T C ∧ (∀ x, M.mem x Y ↔ M.mem x X ∧ M.mem x C) ∧
      ¬ Null_d pairs w T Y ∧ FixedPrefix_d M n Y := by
  obtainₛ V,pv := ⟪𝒫(n)⟫
  obtainₛ Q,pq := ⟪𝒫(X)⟫
  obtainₛ f,fn,read := ⟪t ∈ V ↦ Y ∈ Q | CantorMass.tube_sat_l(X,n,t,Y)⟫ using pairs
  case total => exact fun t _ => tube Z X n t
  case unique =>
    exact fun _ _ U V a b => Z.1.eq_of_same_members U V fun t => (a t).trans (b t).symm
  case bound => exact fun _ Y _ h => (pq Y).mpr fun x hx => ((h x).mp hx).1
  obtain_dep ⟨I,_,fi,ran⟩ := finite_range Z hw (small_words Z hw hn pv) fn
  obtainₛ J,cut := ⟪Y ∈ I | ∃ t, entry_sat_l(t,Y,f)⟫
  have fj := ZF.finite_subset_l pairs zf fi (show M.MemberSubset J I from fun Y hy => ((cut Y).mp hy).1)
  apply Classical.byContradiction
  intro none
  apply big
  apply countable_union Z hw py (ZF.finite_countable_l pairs zf hw fj)
  · intro Y hy
    obtain_dep ⟨_,t,ty⟩ := (cut Y).mp hy
    have cell := ((read t Y).mp ty).2
    obtain_dep ⟨C,c⟩ := tube Z T n t
    apply Classical.byContradiction
    intro pos
    refine none ⟨C,Y,clopen_tube hn c,?_,pos,?_⟩
    · intro x
      exact (cell x).trans ⟨fun h => ⟨h.1,(c x).mpr ⟨xt x h.1,h.2⟩⟩,
        fun h => ⟨h.1,((c x).mp h.2).2⟩⟩
    exact fun x hx y hy => CantorMass.link (flip ((cell x).mp hx).2) ((cell y).mp hy).2
  intro x hx
  obtain_dep ⟨t,_,tn,_,_,p⟩ := decompose Z n x
  obtain_dep ⟨Y,_,ty⟩ := fn.2.2 t ((pv t).mpr tn)
  exact ⟨Y,(cut Y).mpr ⟨ran t Y ty,t,ty⟩,(((read t Y).mp ty).2 x).mpr ⟨hx,patch_on p⟩⟩

theoremₛ construct (hw : M.IsOmega w) (alpha : RandomCode.Alphabet_d pairs w E)
    (inf : M.IsInfiniteCardinal pairs w μ) (sz : card S μ)
    (reals : ∀ f, M.mem f S → func f w w) :
    ∃ I V T, card I μ ∧ Order_d pairs w E S I V T := by
  obtainₛ T,py := ⟪𝒫(w)⟫
  obtain_dep ⟨B,small,meas,cl,tail⟩ := basis Z hw py alpha inf sz reals
  obtain_dep ⟨I,si,gen⟩ := generated Z hw inf small T
  obtain_dep ⟨V,pos⟩ := positive Z hw py meas gen
  have le := pos.2.2.2.1
  refine ⟨I,V,T,si,pos,?_,?_⟩
  · intro n hn X hx
    obtain ⟨m,big⟩ := pos.2.2.1 X hx
    obtain_dep ⟨C,Y,c,meet,large',fixed⟩ := fixed_prefix Z hw py hn m.1 big
    have hy := intersect_base Z hw gen hx (cl C c) meet large'
    exact ⟨Y,hy,(le Y hy X hx).mpr (fun t ht => ((meet t).mp ht).1),fixed⟩
  intro f hf X hx
  obtain ⟨m,big⟩ := pos.2.2.1 X hx
  obtain_dep ⟨k,U,Y,hk,h,meet,large'⟩ := safe_cut Z hw py alpha (reals f hf) m.1 big
  have hy := intersect_base Z hw gen hx (tail f hf k hk U h) meet large'
  refine ⟨Y,hy,(le Y hy X hx).mpr (fun t ht => ((meet t).mp ht).1),k,hk,?_⟩
  intro x tx i hi ik v iv hit
  exact ((h x).mp ((meet x).mp tx).2).2 ⟨i,hi,ik,v,iv,hit⟩

end Guardrail.Random
end InfinitaryCombinatorics.CountableSupport
