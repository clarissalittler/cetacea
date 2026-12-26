# even_odd: Even and Odd
needs:

A number is **even** when it is twice an integer, and **odd** when it is one
more than twice an integer:

    Even(n) means: exists k : Int, n = 2 * k
    Odd(n)  means: exists k : Int, n = 2 * k + 1

Almost every proof about these words has two moves. If you *know* that `n` is
even, take out the `k`. If you *want* to show that `n` is even, say what the
`k` is.

## int_even_ten: Name the number
theorem: int_even_ten : Even(10)
tactics: exists, arith

To show that 10 is even, find an integer `k` with `10 = 2 * k`. Type
`exists` and then your number.

What is left is an equation, and `arith` finishes an equation that follows by
algebra.

### hint
Half of 10 is 5, so start with `exists 5`.
### hint
Then type `arith`.

### done
Every "is even" proof ends this way: here is the number, and here is the
algebra that shows it works.

## int_odd_negative: Negative numbers too
theorem: int_odd_negative : Odd(-7)

These are integers, so the number you name may be negative.

### hint
You need `-7 = 2 * k + 1`. Solve that for `k`.
### hint
`exists -4`, and then `arith`.

### done
`-7 = 2 * (-4) + 1`. With `-3` it would be `-5`.

## int_even_four_more: An answer with a variable
theorem: int_even_four_more (n : Int) : Even(2 * n + 4)

Now the number depends on `n`, so the `k` you name has to depend on `n` too.
You can type any expression after `exists`.

### hint
Take a 2 out of `2 * n + 4`. What is left in the parentheses?
### hint
`exists n + 2`, and then `arith`.

### done
On paper you would write `2n + 4 = 2(n + 2)`, and say that `n + 2` is an
integer.

## int_even_mul: What is given
theorem: int_even_mul (a b : Int) : Even(a) -> Even(a * b)
tactics: intro, obtain, rewrite

This says "if `a` is even, then `a * b` is even". Start by supposing that `a`
is even: `intro h` puts it under **Given**.

That `a` is even means that there is a `k` with `a = 2 * k`. To take it out,
type

    obtain k hk := h

Now `k` is a number you can use, and `hk` is the equation about it.

### hint
After `intro h` and `obtain k hk := h`, you know `a = 2 * k`. So `a * b` is
`2 * k * b`.
### hint
The number to name is `k * b`: type `exists k * b`.
### hint
`arith` does not multiply an equation by a variable for you. Type
`rewrite hk` to put `2 * k` in place of `a`, and then `arith`.

### done
This is the first real proof of the world. Below, put it together the way you
would hand it in.

### paper
Let `a` and `b` be integers, and suppose that `a` is even.
By the definition of even, `a = 2 * k` for some {{integer `k`|real number `k`|even integer `k`}}.
Then `a * b = 2 * k * b = 2 * (k * b)`.
Since `k * b` is {{an integer|even|a multiple of 2}}, this has the form 2 times an integer.
So `a * b` is even.

## int_even_add: Two different numbers
theorem: int_even_add (a b : Int) : Even(a) -> Even(b) -> Even(a + b)

Two assumptions this time. You can introduce both at once with `intro ha hb`.

Take out a number from each. They need different names, because nothing says
that `a` and `b` are the same.

### hint
`obtain j hj := ha` and `obtain k hk := hb`.
### hint
`a + b` is `2 * j + 2 * k`. What is that divided by 2?
### hint
`exists j + k`, and then `arith`.

### done
Using the same letter for both is the most common mistake in this proof on
paper. It would only prove the case where `a = b`.

### paper
Let `a` and `b` be {{even integers|integers with `a = b`|odd integers}}.
Then `a = 2 * j` and `b = 2 * k` for some {{integers `j` and `k`|integer `j`, with `k = j`|even integers `j` and `k`}}.
So `a + b = 2 * j + 2 * k = 2 * (j + k)`.
Since `j + k` is an integer, `a + b` is even.

## int_odd_add: Odd plus odd
theorem: int_odd_add (a b : Int) : Odd(a) -> Odd(b) -> Even(a + b)

The same plan, with a little more algebra.

### hint
You will know `a = 2 * j + 1` and `b = 2 * k + 1`. Add them, and take out a 2.

### done
`(2j + 1) + (2k + 1) = 2(j + k + 1)`.

## int_even_add_odd: Even plus odd
theorem: int_even_add_odd (a b : Int) : Even(a) -> Odd(b) -> Odd(a + b)

Watch what you have to show: this time the sum is odd.

### hint
Write `a + b` as 2 times something, plus 1.

## int_odd_mul: Odd times odd
theorem: int_odd_mul (a b : Int) : Odd(a) -> Odd(b) -> Odd(a * b)

Multiply out `(2 * j + 1) * (2 * k + 1)` on paper before you name the number.

If `arith` complains, it probably needs you to `rewrite` both equations into
the goal first. It does not multiply equations together by itself.

### hint
`(2j + 1)(2k + 1) = 4jk + 2j + 2k + 1`.
### hint
The number to name is `2 * j * k + j + k`.

### done
You have now proved all the rules for adding and multiplying even and odd
numbers that people use without thinking.

## int_odd_consecutive: Next door neighbours
theorem: int_odd_consecutive (n : Int) : Odd(n + (n + 1))

The last one says that two consecutive integers always have an odd sum. There
is nothing to suppose, so go straight to the goal.

### done
On to divisibility, where the 2 becomes any number.
