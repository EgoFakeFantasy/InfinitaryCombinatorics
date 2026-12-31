import Formalizations.CHBracket.PoolReflection
import Formalizations.CHBracket.PoolConstruction

/-!
# Realizing the pool invariants by a graded system over the quotient

The state map only has to preserve the weak extension relation. The
auxiliary information used for fusion can be forgotten by that map.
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

variable {κ X Y A B R C Q : S.Domain}
namespace Pool
open Characteristics.Towers
variable {w D H V U L T W F G J E K O P N I₀ I₁ α β γ δ η ν ξ ζ
  f g h c d a b p q r s t u v x y z i j k l m n o : S.Domain}
local_alias "seq" => fun F i => S.IsSetFunction pairs F ∧ S.IsDomainOf pairs i F
local_alias "func" => S.IsSetFunctionFromTo pairs
local_alias "card" => S.CardinalLessOrEqual pairs
local_alias "Inf" => S.IsInfiniteCardinal pairs w X
open Object Last
variable {M γ₀ δ₀ ν₀ ν₁ x₀ x₁ B₀ B₁ : S.Domain}
open Cuts Cuts.Reading Cuts.Reflection Palette
variable {Z₀ Z₁ C₀ C₁ F₀ F₁ G₀ G₁ Y₀ Y₁ U₀ U₁ e α₀ ξ₀ x' y' : S.Domain}

set_predicate Seed_d / poolSeed_m (X K B V Z₀ F G h U p) in S :=
  ⟪∃ t ∈ B, rd_entry0_sat_l(p,t,h) ∧ ∃ r ∈ X, inOpen_sat_l(B,V,Z₀,r,t) ∧
    ∀ s ∈ X, together_sat_l(B,V,Z₀,r,s) → fits_sat_l(K,F,G,s,U)⟫

set_predicate Won_d / poolWon_m (X κ B V Z₀ d C K f g F G a b h i p) in S :=
  ⟪∃ t ∈ B, rd_entry0_sat_l(p,t,h) ∧ Respond_d(X,κ,B,V,Z₀,d,C,K,f,g,F,G,a,b,i,t)⟫

structure States (I : kpair_convention_l.Interpretation S)
    (w X K L B V Z₀ O F G Q R h : S.Domain) : Prop where
  graded : Graded I w Q R
  map : S.IsSetFunctionFromTo I h Q B
  /-- Below in the separative modification of the quotient. This allows
  representatives with different prefixes in the root generic. -/
  mono : ∀ p q t s, Rd_entry_d p t h → Rd_entry_d q s h → Le_d (S := S) w R q p →
    ConeAt_d (S := S) B V t s
  preliminary : ∀ p t, Rd_entry_d p t h → Preliminary_d (S := S) X B V Z₀ O t
  seeds : ∀ U, S.mem U L → ∃ p, S.mem p Q ∧ Seed_d (S := S) X K B V Z₀ F G h U p
  separate : Separated X K B V Z₀ F G

def Step (w X κ D B V Z₀ d C K f g F G a b H Q R h : S.Domain) :=
  ∀ p, S.mem p Q → ∀ n, S.mem n w → ∃ W, S.mem W D ∧
    ∀ i, S.mem i W → S.mem i H → ∃ q, S.mem q Q ∧ Triple_d (S := S) R n q p ∧
      Won_d (S := S) X κ B V Z₀ d C K f g F G a b h i q

theorem keep_response (pos : Poset_d (S := S) B V)
    (le : ConeAt_d (S := S) B V t x)
    (r : Respond_d (S := S) X κ B V Z₀ d C K f g F G a b i t) :
    Respond_d (S := S) X κ B V Z₀ d C K f g F G a b i x := by
  intro y hy yx
  obtain ⟨z,hz,zy,zt⟩ := le _ hy yx
  obtain ⟨v,hv,vz,s⟩ := r _ hz zt
  exact ⟨v,hv,pos.2.1 _ hv _ hz _ hy vz zy,s⟩

include Z

theoremₛ seed_pool (hx : S.IsHartogsNumber pairs X w) (sz : card L X)
    (st : States pairs w X K L B V Z₀ O F G Q R h) :
    ∃ A, S.MemberSubset A Q ∧ card A X ∧
      ∀ U, S.mem U L → ∃ p, S.mem p A ∧ Seed_d (S := S) X K B V Z₀ F G h U p := by
  let ρ := ((((((((Definable.nilEnv X).push X).push K).push B).push V).push Z₀).push F).push G).push h
  let φ : BinarySchema 8 := {
    code := closedₛ poolSeed_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read U p : φ.denote ρ U p ↔ Seed_d (S := S) X K B V Z₀ F G h U p :=
    readₛ poolSeed_sat_l Z.1 ((ρ.push U).push p) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨A,s,t,_,u⟩ := choose_small Z hx.1 sz φ ρ _ read st.seeds
  exact ⟨A,s,t,u⟩

theoremₛ success (X κ B V Z₀ d C K f g F G a b Q h : S.Domain) :
    ∃ Y, Table κ Q Y (Won_d (S := S) X κ B V Z₀ d C K f g F G a b h) := by
  obtain ⟨P,t⟩ := KP.kprod_exists_l kp κ Q
  obtainₛ Y, y := ⟪z ∈ P | ∃ i p, kpair0_sat_l(z,i,p) ∧
    poolWon_sat_l(X,κ,B,V,Z₀,d,C,K,f,g,F,G,a,b,h,i,p)⟫
  exact ⟨Y,cut_table kp t y⟩

theoremₛ realize (data : ReflectionData pairs w X κ D B V Z₀ J d C c)
    (sz : card L X) (lab : Labels X κ K B V Z₀ J O H F G f g)
    (st : States pairs w X K L B V Z₀ O F G Q R h)
    (step : Step w X κ D B V Z₀ d C K f g F G a b H Q R h) :
    ∃ Y A, Inputs pairs w X κ D K L c a b Q R Y A H f g := by
  obtain ⟨A,s,r,u⟩ := seed_pool Z data.hx sz st
  obtain ⟨Y,l⟩ := success Z X κ B V Z₀ d C K f g F G a b Q h
  refine ⟨Y,A,st.graded,?_,?_,s,r,lab.consistent st.separate,?_⟩
  · intro i p q _ m e n
    obtain ⟨k,_,t,v,a',c'⟩ := (l.2 _ _).mp n
    obtain ⟨x,y,z⟩ := st.map.2.2 q m
    exact (l.2 _ _).mpr ⟨k,m,x,y,z,keep_response data.pos (st.mono _ _ _ _ a' z e) c'⟩
  · intro p m n j
    obtain ⟨W,k,e⟩ := step _ m _ j
    refine ⟨W,k,fun i y z => ?_⟩
    obtain ⟨q,t,x,o⟩ := e _ y z
    exact ⟨q,t,x,(l.2 _ _).mpr ⟨((data.large.1 _ k).1 _ y),t,o⟩⟩
  intro U m
  obtain ⟨p,k,t,v,y,r,r',j,f'⟩ := u _ m
  refine ⟨p,k,?_⟩
  intro q z e E se eh sm ans W w'
  obtain ⟨x,d',b'⟩ := st.map.2.2 _ z
  obtain ⟨v',hv,vx,vt⟩ := st.mono _ _ _ _ y b' e _ d' (data.pos.1 _ d')
  refine reflect Z data lab se eh sm w' hv r' (keep_open data.pos v hv vt j) f'
    (fun _ m _ l k => st.preliminary _ _ b' _ m _ l (data.pos.2.1 _ l _ hv _ d' k vx)) ?_
  intro i t'
  obtain ⟨_,_,a',_,l',u'⟩ := (l.2 _ _).mp (ans i t')
  exact keep_answer data.pos d' hv vx (st.map.1.2 _ _ _ l' b' ▸ u')

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
