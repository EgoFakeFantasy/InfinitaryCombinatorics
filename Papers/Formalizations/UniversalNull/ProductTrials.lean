import Formalizations.UniversalNull.SampleExtension
import Formalizations.UniversalNull.BirthProduct
import CantorCost

/-! Product of two filters of finite samples. A basic neighbourhood
contains all product samples from one neighbourhood in each factor. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {w U W X Y I J L H K Q P E C i j k l n f g h u v m p q r s : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

local_alias "prod" => M.IsCartesianProduct pairs
variable {N O Z' D' E' J' I' L' W' U' V' X' Y' : M.Domain}

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Blocks_d / blocks_m (I H P) in M using K₀ :=
  ⟪∀ W, W ∈ P ↔ ∃ U ∈ I, ∃ V ∈ H, Formula.satisfies_isCartesianProduct_iff(W,U,V)⟫

set_predicate Wide_d / wide_m (L E W) in M using K₀ :=
  ⟪∃ X ∈ L, ∃ Y ∈ E, ∀ U ∈ X, ∀ V ∈ Y, ∀ D,
    Formula.satisfies_isCartesianProduct_iff(D,U,V) → D ∈ W⟫
end

theoremₛ product_trials (hw : M.IsOmega w)
    (left : Trials_d pairs w J I L) (right : Trials_d pairs w K H E)
    (jk : prod N J K) :
    ∃ P O, Trials_d pairs w N P O ∧ Blocks_d pairs I H P ∧
      ∀ W, M.mem W O ↔ M.MemberSubset W P ∧ Wide_d pairs L E W := by
  obtainₛ Q,pow := ⟪𝒫(N)⟫
  obtainₛ P,cut := ⟪D ∈ Q | ∃ U ∈ I, ∃ V ∈ H, Formula.satisfies_isCartesianProduct_iff(D,U,V)⟫ using pairs
  have sub {D U V} (du : prod D U V) (ui : M.mem U I) (vh : M.mem V H) :
      M.MemberSubset D N := by
    intro x hx
    obtain_dep ⟨a,au,b,bv,key⟩ := (du x).mp hx
    exact (jk x).mpr ⟨a,(left.1 U ui).1 a au,b,(right.1 V vh).1 b bv,key⟩
  have blocks : Blocks_d pairs I H P := by
    intro D
    apply (cut D).trans
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain_dep ⟨U,ui,V,vh,du⟩ := h
    exact (pow D).mpr (sub du ui vh)
  obtainₛ A,power := ⟪𝒫(P)⟫
  obtainₛ O,base := ⟪W ∈ A | wide_sat_l(L,E,W)⟫ using pairs
  have read W := (base W).trans (and_congr (power W) Iff.rfl)
  refine ⟨P,O,⟨?_,⟨fun W h => ((read W).mp h).1,?_,?_,?_⟩,?_⟩,blocks,read⟩
  · intro D dp
    obtain_dep ⟨U,ui,V,vh,du⟩ := (blocks D).mp dp
    obtain_dep ⟨_,fu,a,au⟩ := left.1 U ui
    obtain_dep ⟨_,fv,b,bv⟩ := right.1 V vh
    obtain_dep ⟨x,key⟩ := (pairs).total a b
    exact ⟨sub du ui vh,ZF.finite_product_l pairs zf hw fu fv du,x,(du x).mpr ⟨a,au,b,bv,key⟩⟩
  · exact (read P).mpr ⟨fun _ h => h,I,left.2.1.2.1,H,right.2.1.2.1,
      fun U ui V vh D du => (blocks D).mpr ⟨U,ui,V,vh,du⟩⟩
  · intro W W' wo ww wp
    obtain_dep ⟨_,X,xl,Y,ye,all⟩ := (read W).mp wo
    exact (read W').mpr ⟨wp,X,xl,Y,ye,fun U u V v D d => ww D (all U u V v D d)⟩
  · intro W W' wo wo'
    obtain_dep ⟨wp,X,xl,Y,ye,all⟩ := (read W).mp wo
    obtain_dep ⟨_,X',xl',Y',ye',all'⟩ := (read W').mp wo'
    obtain_dep ⟨B,bl,bx,bx'⟩ := left.2.1.2.2.2 X X' xl xl'
    obtain_dep ⟨C,ce,cy,cy'⟩ := right.2.1.2.2.2 Y Y' ye ye'
    obtainₛ D,meet := ⟪x ∈ W | x ∈ W'⟫
    exact ⟨D,(read D).mpr ⟨fun x h => wp x ((meet x).mp h).1,B,bl,C,ce,
      fun U u V v S d => (meet S).mpr ⟨all U (bx U u) V (cy V v) S d,
        all' U (bx' U u) V (cy' V v) S d⟩⟩,fun x h => ((meet x).mp h).1,
        fun x h => ((meet x).mp h).2⟩
  intro W wo
  obtain_dep ⟨_,X,xl,Y,ye,all⟩ := (read W).mp wo
  obtain_dep ⟨U,ux⟩ := left.2.2 X xl
  obtain_dep ⟨V,vy⟩ := right.2.2 Y ye
  obtainₛ D,du := ⟪U × V⟫ using pairs
  exact ⟨D,all U ux V vy D du⟩

/-- If the two selected sets have frequencies at least 1/n and
1/m, any superset of their product has frequency at least 1/k for
any k bounding the size of n × m. -/
theoremₛ lower_product (first : CantorMass.Lower_d pairs n X U)
    (second : CantorMass.Lower_d pairs m Y V)
    (uv : prod D U V) (nm : prod K n m) (size : card K k)
    (hit : ∀ a, M.mem a X → ∀ b, M.mem b Y → ∀ c, KPair_d M c a b → M.mem c H) :
    CantorMass.Lower_d pairs k H D := by
  obtain_dep ⟨A,nx,ua⟩ := first
  obtain_dep ⟨B,my,vb⟩ := second
  obtainₛ C,ab := ⟪A × B⟫ using pairs
  obtainₛ E,xb := ⟪X × B⟫ using pairs
  obtainₛ F,ne := ⟪n × E⟫ using pairs
  obtainₛ G,xy := ⟪X × Y⟫ using pairs
  obtainₛ J,mg := ⟪m × G⟫ using pairs
  obtainₛ P,nj := ⟪n × J⟫ using pairs
  obtainₛ Q,kg := ⟪K × G⟫ using pairs
  obtainₛ T,kh := ⟪k × H⟫ using pairs
  have sub : M.MemberSubset G H := by
    intro c hc
    obtain_dep ⟨a,ax,b,by',key⟩ := (xy c).mp hc
    exact hit a ax b by' c key
  open CantorMass in
    exact ⟨T,kh,trans Z (product Z uv ab ua vb)
      (trans Z (assoc Z nx ab xb ne)
        (trans Z (product Z ne nj (refl Z n) (commute Z my xb xy mg))
          (trans Z (unassoc Z nm kg mg nj) (product Z kg kh size (inc Z sub)))))⟩

theoremₛ rectangle_frequency (nm : prod W n m) (size : card W k)
    (first : Frequent_d pairs L F n x) (second : Frequent_d pairs E G m y)
    (left : Trials_d pairs w J I L) (right : Trials_d pairs w K H E)
    (blocks : Blocks_d pairs I H P)
    (read : ∀ W, M.mem W O ↔ M.MemberSubset W P ∧ Wide_d pairs L E W)
    (hit : ∀ a, M.mem a J → Vote_d M F x a → ∀ b, M.mem b K → Vote_d M G y b →
      ∀ c, KPair_d M c a b → Vote_d M T d c) :
    Frequent_d pairs O T k d := by
  obtain_dep ⟨X,xl,big⟩ := first
  obtain_dep ⟨Y,ye,large⟩ := second
  obtainₛ C,cut := ⟪D ∈ P | enough_sat_l(T,k,d,D)⟫ using pairs
  refine ⟨C,(read C).mpr ⟨fun D h => ((cut D).mp h).1,X,xl,Y,ye,?_⟩,
    fun D h => ((cut D).mp h).2⟩
  intro U ux V vy D uv
  have ui := left.2.1.1 X xl U ux
  have vh := right.2.1.1 Y ye V vy
  refine (cut D).mpr ⟨(blocks D).mpr ⟨U,ui,V,vh,uv⟩,?_⟩
  intro Z' part
  obtainₛ U',aa := ⟪a ∈ U | vote_sat_l(F,x,a)⟫
  obtainₛ V',bb := ⟪b ∈ V | vote_sat_l(G,y,b)⟫
  apply lower_product Z (big U ux U' aa) (large V vy V' bb) uv nm size
  intro a ha b hb c key
  obtain ⟨au,ax⟩ := (aa a).mp ha
  obtain ⟨bv,by'⟩ := (bb b).mp hb
  exact (part c).mpr ⟨(uv c).mpr ⟨a,au,b,bv,key⟩,
    hit a ((left.1 U ui).1 a au) ax b ((right.1 V vh).1 b bv) by' c key⟩

theoremₛ positive_rectangle (hw : M.IsOmega w)
    (first : Frequent_d pairs L F n x) (second : Frequent_d pairs E G m y)
    (hn : M.mem n w) (hm : M.mem m w)
    (left : Trials_d pairs w J I L) (right : Trials_d pairs w K H E)
    (blocks : Blocks_d pairs I H P)
    (read : ∀ W, M.mem W O ↔ M.MemberSubset W P ∧ Wide_d pairs L E W)
    (hit : ∀ a, M.mem a J → Vote_d M F x a → ∀ b, M.mem b K → Vote_d M G y b →
      ∀ c, KPair_d M c a b → Vote_d M T d c) :
    ∃ k, M.mem k w ∧ Frequent_d pairs O T k d := by
  obtainₛ W,nm := ⟪n × m⟫ using pairs
  obtain_dep ⟨k,hk,size⟩ := ZF.finite_product_l pairs zf hw ⟨n,hn,CantorMass.refl Z n⟩
    ⟨m,hm,CantorMass.refl Z m⟩ nm
  exact ⟨k,hk,rectangle_frequency Z nm size first second left right blocks read hit⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
