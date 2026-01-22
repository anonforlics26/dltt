{-# OPTIONS --safe #-}
module Base where

open import Prelude public


data sply (ℓ : Level) : ityp (ℓ-suc ℓ) where
  ◇ : sply ℓ
  ι : {A : ityp ℓ} (a : A) → sply ℓ
  _⨾_ : sply ℓ → sply ℓ → sply ℓ
  [_,_] : sply ℓ → sply ℓ → sply ℓ
  Λ : (A : ityp ℓ) → (Δ : A → sply ℓ) → sply ℓ
  ! : sply ℓ → sply ℓ

infixr -12 _⨾_
infixr 30 [_,_]

module _ {ℓ : Level} where
  infixl -100 _⊩_
  infixr 11 _⨾ᶠ_
  infixl 10 _∘_

  data _⊩_ : sply ℓ → sply ℓ → ityp (ℓ-suc ℓ) where
    id : ∀ Δ → Δ ⊩ Δ
    _∘_ : ∀ {Δ₀ Δ₁ Δ₂} → Δ₁ ⊩ Δ₂ → Δ₀ ⊩ Δ₁ → Δ₀ ⊩ Δ₂
    _⨾ᶠ_ : ∀ {Δ₀ Δ₁ Δ₂ Δ₃} → Δ₀ ⊩ Δ₁ → Δ₂ ⊩ Δ₃ → Δ₀ ⨾ Δ₂ ⊩ Δ₁ ⨾ Δ₃

    unitr : ∀ Δ → Δ ⨾ ◇ ⊩ Δ
    unitr' : ∀ Δ → Δ ⊩ Δ ⨾ ◇
    swap : ∀ Δ₀ Δ₁ → Δ₀ ⨾ Δ₁ ⊩ Δ₁ ⨾ Δ₀
    assoc : ∀ Δ₀ Δ₁ Δ₂ → Δ₀ ⨾ (Δ₁ ⨾ Δ₂) ⊩ (Δ₀ ⨾ Δ₁) ⨾ Δ₂

    curry : ∀ {Δ₀ Δ₁ Δ₂} →  (Δ₀ ⨾ Δ₁) ⊩ Δ₂ → Δ₀ ⊩ [ Δ₁ , Δ₂ ]
    uncurry : ∀ {Δ₀ Δ₁ Δ₂} → Δ₀ ⊩ [ Δ₁ , Δ₂ ] →  (Δ₀ ⨾ Δ₁) ⊩  Δ₂

    bind : {Δ : sply ℓ} {(A , Θ) : Σ⟨ A ∶ ityp ℓ ⟩ (A → sply ℓ)}
      → ((x : A) → Δ ⊩ Θ x) → (Δ ⊩ Λ A Θ)
    free : {Δ : sply ℓ}  {(A , Θ) : Σ⟨ A ∶ ityp ℓ ⟩ (A → sply ℓ)}
      → (Δ ⊩ Λ A Θ) → ((x : A) → Δ ⊩ Θ x)

    !ᶠ : ∀ {Δ₀ Δ₁} → Δ₀ ⊩ Δ₁ → ! Δ₀ ⊩ ! Δ₁
    use : ∀ {Δ} → ! Δ ⊩ Δ
    mult : ∀ {Δ} → ! Δ ⊩ ! (! Δ)
    coh◇ : ◇ ⊩ ! ◇
    coh⨾ : ∀ {Δ₀ Δ₁} → ! Δ₀ ⨾ ! Δ₁ ⊩ ! (Δ₀ ⨾ Δ₁)
    coh⨾' : ∀ {Δ₀ Δ₁} → ! (Δ₀ ⨾ Δ₁) ⊩ ! Δ₀ ⨾ ! Δ₁

    dupl : ∀ {Δ} → ! Δ ⊩ ! (Δ ⨾ Δ)
    erase : ∀ {Δ} → ! Δ ⊩ ◇


private
  variable
    ℓ ℓ' : Level


infixl 25 Λ
syntax Λ A (λ x → Δ) = Λ⟨ x ∶ A ⟩ Δ



unitl : ∀ (Δ : sply ℓ) → ◇ ⨾ Δ ⊩ Δ
unitl Δ = unitr Δ ∘ swap ◇ Δ

unitl' : ∀ (Δ : sply ℓ) → Δ ⊩ ◇ ⨾ Δ
unitl' Δ = swap Δ ◇ ∘ unitr' Δ



assoc' : ∀ (Δ₀ Δ₁ Δ₂ : sply ℓ) → (Δ₀ ⨾ Δ₁) ⨾ Δ₂ ⊩ Δ₀ ⨾ (Δ₁ ⨾ Δ₂)
assoc' x y z = swap (y ⨾ z) x
  ∘ assoc y z x
  ∘ id y ⨾ᶠ swap x z
  ∘ swap (x ⨾ z) y
  ∘ swap z x ⨾ᶠ id y
  ∘ assoc z x y
  ∘ swap (x ⨾ y) z



_^_ : sply ℓ → ℕ → sply ℓ
Δ ^ zero = ◇
Δ ^ (suc m) = Δ ⨾ (Δ ^ m)

infixr 50 _^_

⊩^ : ∀{ℓ}{Δ₀ Δ₁ : sply ℓ} → (m : ℕ) → Δ₀ ⊩ Δ₁ → (Δ₀ ^ m) ⊩ (Δ₁ ^ m)
⊩^ zero δ = id ◇
⊩^ (suc m) δ = δ ⨾ᶠ ⊩^ m δ

^asrec : sply ℓ → ℕ → sply ℓ
^asrec {ℓ} Δ = natElim {A = λ _ → sply ℓ} (λ _ → _⨾ Δ) ◇

⊩^asrec : ∀{ℓ}{Δ₀ Δ₁ : sply ℓ} → Δ₀ ⊩ Δ₁ → (m : ℕ) → (^asrec Δ₀ m) ⊩ (^asrec Δ₁ m)
⊩^asrec {ℓ} {Δ₀} {Δ₁} δ = natElim {A = λ m → (^asrec Δ₀ m) ⊩ (^asrec Δ₁ m)} (λ _ → _⨾ᶠ δ) (id ◇) 

∣_∣ : Bool {ℓ} → ℕ
∣ false ∣ = 0
∣ true ∣ = 1


data ltyp (ℓ : Level) : ityp (ℓ-suc ℓ)

⟦_⟧ : ltyp ℓ → Σ⟨ A ∶ ityp ℓ ⟩ (A → sply ℓ)

_． : ltyp ℓ → ityp ℓ
A ． = ⟦ A ⟧ .fst

infix -4 _．

lin : (A : ltyp ℓ) → A ． → sply ℓ
lin A x = ⟦ A ⟧ .snd x
infix -10 lin
syntax lin A x = x ∶ A


depltyp : {ℓ : Level} → ltyp ℓ → ityp (ℓ-suc ℓ)
depltyp {ℓ} A = A ． → ltyp ℓ

syntax depltyp A = A ⇒ ltyp

depfinltyp : {ℓ : Level} → ltyp ℓ → ityp (ℓ-suc ℓ)
depfinltyp {ℓ} A = Σ⟨ B ∶ (A ． → ltyp ℓ) ⟩ ((x : A ．) → List (B x ．))

syntax depfinltyp A = A ⇒ finltyp


⨂ : (A : ltyp ℓ) → (List (A ．)) → (Δ : A ． → sply ℓ) → sply ℓ
⨂ A [] Δ = ◇
⨂ A (a ∷ as) Δ = Δ a ⨾ ⨂ A as Δ

⨂ᶠ : {A : ltyp ℓ} {as : List (A ．)} {Δ₀ Δ₁ : A ． → sply ℓ}
  → ((x : A ．) → Δ₀ x ⊩ Δ₁ x)
  → ⨂ A as Δ₀ ⊩ ⨂ A as Δ₁
⨂ᶠ {as = []} f = id _
⨂ᶠ {as = a ∷ as} f = f a ⨾ᶠ ⨂ᶠ {as = as} f

⨂lax : {A : ltyp ℓ} {as : List (A ．)} {Δ₀ Δ₁ : A ． → sply ℓ}
  → ⨂ A as Δ₀ ⨾ ⨂ A as Δ₁ ⊩ ⨂ A as (λ x → Δ₀ x ⨾ Δ₁ x)
⨂lax {as = []} = unitl _
⨂lax {as = a ∷ as} = id _ ⨾ᶠ ⨂lax {as = as} ∘ assoc _ _ _ ∘ id _ ⨾ᶠ assoc' _ _ _ ∘ id _ ⨾ᶠ (swap _ _ ⨾ᶠ id _) ∘ id _ ⨾ᶠ assoc _ _ _ ∘ assoc' _ _ _



data ltyp ℓ where
  Ground : (A : ityp ℓ) → ltyp ℓ
  ⊥ᵒ : ltyp ℓ
  ⊤ᵒ : ltyp ℓ
  Boolᵒ : ltyp ℓ
  Πᵒ : (A : ltyp ℓ) → ℕ → (A ⇒ ltyp) → ltyp ℓ
  Π! : (A : ltyp ℓ) → (A ⇒ ltyp) → ltyp ℓ
  Σᵒ : (A : ltyp ℓ) → ℕ → (A ⇒ ltyp) → ltyp ℓ
  Wᵒ : (A : ltyp ℓ) → ℕ → (A ⇒ finltyp) → ltyp ℓ



⟦ Ground A ⟧ = A , ι
⟦ ⊥ᵒ ⟧ = ⊥ , λ ()
⟦ ⊤ᵒ ⟧ = ⊤ , (λ _ → ◇)
⟦ Boolᵒ ⟧ = Bool , (λ _ → ◇)
⟦ Πᵒ A m B ⟧ = ((x : A ．) → B x ．) , λ f → Λ⟨ x ∶ A ． ⟩ [ (x ∶ A) ^ m , f x ∶ B x ]
⟦ Π! A B ⟧ = ((x : A ．) → B x ．) , λ f → Λ⟨ x ∶ A ． ⟩ [ ! (x ∶ A) , f x ∶ B x ]
⟦ Σᵒ A m B ⟧ = Σ (A ．) (λ x → B x ．) , λ (x , y) → (x ∶ A) ^ m ⨾ y ∶ B x
⟦ Wᵒ A m (B , Bfin) ⟧ = W (A ．) (λ x → B x ．) , recW (λ x Δ → (x ∶ A) ^ m ⨾ ⨂ (B x) (Bfin x) Δ )


module _ {Δ : sply ℓ} {A : ltyp ℓ} {x : A ．} where
  eval : Δ ⊩ x ∶ A → A ．
  eval _ = x


Varᵒ : (A : ltyp ℓ) → (x : A ．) → x ∶ A ⊩ x ∶ A
Varᵒ A x = id (x ∶ A)




infixr -9 Πᵒ
syntax Πᵒ A m (λ x → B) = ⟨ x ∈ A ⟩^ m ⊸ B

Πᵒnd : ltyp ℓ → ℕ → ltyp ℓ → ltyp ℓ
Πᵒnd A m B = Πᵒ A m (λ x → B)
infixr -9 Πᵒnd
syntax Πᵒnd A m B = ⟨ A ⟩^ m ⊸ B

Πᵒnd1 : ltyp ℓ → ltyp ℓ → ltyp ℓ
Πᵒnd1 A B = Πᵒ A 1 (λ x → B)
infixr -9 Πᵒnd1
syntax Πᵒnd1 A B = A ⊸ B


infixr -9 Π!
syntax Π! A (λ x → B) = !⟨ x ∈ A ⟩ ⊸ B

Π!nd : ltyp ℓ → ltyp ℓ → ltyp ℓ
Π!nd A B = Π! A (λ _ → B)
infixr -9 Π!nd
syntax Π!nd A B = !⟨ A ⟩ ⊸ B


infixr -9 Σᵒ
syntax Σᵒ A m (λ x → B) = ⟨ x ∈ A ⟩^ m ⊗ B


Σᵒnd : ltyp ℓ → ℕ → ltyp ℓ → ltyp ℓ
Σᵒnd A m B = Σᵒ A m (λ x → B)
infixr -9 Σᵒnd
syntax Σᵒnd A m B = ⟨ A ⟩^ m ⊗ B

Σᵒnd1 : ltyp ℓ → ltyp ℓ → ltyp ℓ
Σᵒnd1 A B = Σᵒ A 1 (λ x → B)
infixr -9 Σᵒnd1
syntax Σᵒnd1 A B = A ⊗ B

