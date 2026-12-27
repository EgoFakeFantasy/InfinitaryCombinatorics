import Formalizations.CHBracket.MarkedFilters

/-!
# A maximal set of compatible decisions at a cut

A chain union is closed under intersections because any two decisions
already occur together at a single member of the chain.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}

set_predicate Includes_d / includes_m (B F G) in S :=
  ⟪∀ d ∈ B, ∀ U, rd_entry0_sat_l(d,U,F) → rd_entry0_sat_l(d,U,G)⟫

namespace Marking
variable {P Q : System S J} (m : Marking P Q)
variable {U V W A X F G H d e r : S.Domain}

theorem congr (f : m.Accepts i F)
    (h : ∀ d, P.Has d → ∀ U, Rd_entry_d d U F ↔ Rd_entry_d d U G) : m.Accepts i G := by
  refine ⟨fun d k => (h d k _).mp (m.all f k),?_,?_⟩
  · intro d k U u
    have t := (h _ k _).mpr u
    exact ⟨m.valid f k t,m.early f k t,fun _ a b => (h _ a _).mp (m.down f k t a b),
      fun _ a b => (h _ a _).mp (m.restrict f k t b),fun _ _ g => m.possible f t g⟩
  intro d k U V W a b c
  exact (h _ k _).mp (f.2.2 d k _ _ _ ((h _ k _).mpr a) ((h _ k _).mpr b) c)

theorem trim (x : Rectangle P Q X) (f : m.Accepts i F) :
    ∃ G, S.MemberSubset G X ∧ m.Accepts i G ∧
      ∀ d, P.Has d → ∀ U, Rd_entry_d d U F ↔ Rd_entry_d d U G := by
  have Z := P.zf
  obtainₛ G, g := ⟪z ∈ X | z ∈ F⟫
  have h : ∀ d, P.Has d → ∀ U, Rd_entry_d d U F ↔ Rd_entry_d d U G := by
    intro d k U
    constructor
    · intro t
      obtain ⟨z,p,q⟩ := t
      exact ⟨z,p,(g _).mpr ⟨(x _).mpr ⟨d,k,U,m.valid f k ⟨z,p,q⟩,p⟩,q⟩⟩
    rintro ⟨z,p,q⟩
    exact ⟨z,p,((g _).mp q).2⟩
  exact ⟨G,fun _ u => ((g _).mp u).1,m.congr f h,h⟩

theorem subset {d U F G} (s : S.MemberSubset F G) (u : Rd_entry_d d U F) :
    Rd_entry_d d U G := by
  obtain ⟨x,p,h⟩ := u
  exact ⟨x,p,s _ h⟩

theorem union_read (g : S.IsUnionOf G A) :
    Rd_entry_d d U G ↔ ∃ F, S.mem F A ∧ Rd_entry_d d U F := by
  constructor
  · rintro ⟨z,p,k⟩
    obtain ⟨F,h,t⟩ := (g _).mp k
    exact ⟨F,h,z,p,t⟩
  rintro ⟨F,h,z,p,t⟩
  exact ⟨z,p,(g _).mpr ⟨F,h,t⟩⟩

theorem chain_union (a : ∃ F, S.mem F A) (s : ∀ F, S.mem F A → m.Accepts i F)
    (c : Chain S A) (g : S.IsUnionOf G A) : m.Accepts i G := by
  refine ⟨?_,?_,?_⟩
  · intro d k
    obtain ⟨F,t⟩ := a
    exact (union_read g).mpr ⟨F,t,m.all (s F t) k⟩
  · intro d k U u
    obtain ⟨F,t,v⟩ := (union_read g).mp u
    have f := s _ t
    exact ⟨m.valid f k v,m.early f k v,
      fun _ h l => (union_read g).mpr ⟨F,t,m.down f k v h l⟩,
      fun _ _ b => (union_read g).mpr ⟨F,t,m.restrict f k v b⟩,fun _ _ q => m.possible f v q⟩
  intro d k U V W u v h
  obtain ⟨F,t,p⟩ := (union_read g).mp u
  obtain ⟨H,b,q⟩ := (union_read g).mp v
  apply (union_read g).mpr
  rcases c _ t _ b with l|l
  · exact ⟨H,b,(s _ b).2.2 _ k _ _ _ (subset l p) q h⟩
  exact ⟨F,t,(s _ t).2.2 _ k _ _ _ p (subset l q) h⟩

theorem maximize (f : m.Accepts i F) :
    ∃ G, m.MaximalAt i G ∧ Includes_d (S := S) P.B F G := by
  have Z := P.zf
  let B := P.B
  let R := P.R
  let L := P.L
  let C := Q.B
  let T := Q.R
  let N := Q.L
  let H := m.H
  obtain ⟨X,x⟩ := rectangle P Q
  obtain ⟨Y,y⟩ := ZF.exists_powerSet Z X
  obtainₛ A, a := ⟪G ∈ Y | accept_sat_l(B,R,L,C,T,N,H,i,G) ∧ includes_sat_l(B,F,G)⟫
  have s (G) (h : S.mem G A) : S.MemberSubset G X ∧ m.Accepts i G ∧ Includes_d (S := S) P.B F G :=
    ⟨(y _).mp ((a _).mp h).1,((a _).mp h).2⟩
  obtain ⟨G,h,t⟩ := maximal P.z A (by
    intro E u c
    by_cases ne : ∃ K, S.mem K E
    · obtain ⟨V,g⟩ := KP.exists_union P.kp E
      have l := m.chain_union ne (fun _ k => (s _ (u _ k)).2.1) c g
      obtain ⟨K,b⟩ := ne
      refine ⟨V,(a _).mpr ⟨(y _).mpr ?_,l,fun d k W w =>
        (union_read g).mpr ⟨K,b,(s _ (u _ b)).2.2 d k W w⟩⟩,fun _ j _ p => (g _).mpr ⟨_,j,p⟩⟩
      intro z m'
      obtain ⟨U,r,p⟩ := (g _).mp m'
      exact (s _ (u _ r)).1 _ p
    obtain ⟨V,g,l,e⟩ := m.trim x f
    exact ⟨V,(a _).mpr ⟨(y _).mpr g,l,fun _ k _ => (e _ k _).mp⟩,fun _ k => (ne ⟨_,k⟩).elim⟩)
  obtain ⟨b,g,l⟩ := s G h
  refine ⟨G,⟨g,?_⟩,l⟩
  intro V v e d k U m'
  obtain ⟨W,o,r,p⟩ := m.trim x v
  have w : S.mem W A := (a _).mpr ⟨(y _).mpr o,r,fun _ n _ u =>
    (p _ n _).mp (e _ n _ (l _ n _ u))⟩
  refine subset (t W w ?_) ((p _ k _).mp m')
  intro z mz
  obtain ⟨a',ha',U',_,q⟩ := (x _).mp (b _ mz)
  obtain ⟨j,hj,n⟩ := (p _ ha' _).mp (e _ ha' U' ⟨z,q,mz⟩)
  exact kpair_unique_l S P.z.1 hj q ▸ n

end Marking
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
